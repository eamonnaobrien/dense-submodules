freeze;

// HomJHomQgeneral.m
//
// Case: J = JacobsonRadical(M) and Q := M/J are both homogeneous, with
// m := #indecomposable summands of Q > 1 and n := #indecomposable
// summands of J >= 1 (paper, Sec 3.3 and 3.4; n = 1 is the case J irreducible,
// Sec 3.2 when Q is homogeneous).
//
// Outline (HomJHomQCase_General):
//  1. Dense sets of J and of Q (lifted to M) -- RestSpaces_General. The
//     completion test below is valid only once K preserves these.
//  2. The equations lambda (alpha_ij) mu^tr = 0, in GF(q)-coordinates of
//     lambda in E1^m and mu in E2^n (BuildHomJHomQEquations), and their
//     normalised variety V_G (NormalisedVariety): the leading non-zero
//     entries of lambda and mu are 1, so each pair ([lambda], [mu]) is
//     represented exactly once.
//  3. Each point of V_G gives a submodule U (ProcessIndices). If A and B
//     are isomorphic, a second complement is added for the first point
//     processed, so that A and B are isomorphic as K-modules.
//  4. If few points need be processed, they are processed directly and the
//     result is dense. With ExclusionRule (the default, paper Lemma
//     3.10) these are points of V_G whose outer products lambda^tr mu span
//     those of all points of V_G (SpanPoints), and "few" means at most (StabilityCount + 1) * SolutionsLimit = 150, the
//     least number that sampling processes; otherwise they are all of V_G,
//     and "few" means at most 3 * (StabilityCount + 1) * SolutionsLimit
//     = 450. An explicit SmallVarietyLimit >= 0 replaces either bound.
//     Otherwise points are sampled until K = G, or the order of K is
//     unchanged for StabilityCount samples, or V_G is exhausted, or (with
//     ExclusionRule) the outer products of the points sampled span a space
//     of the largest possible dimension, so that V_K = V_G. With
//     ExclusionRule, a sampled point is processed only if its outer product
//     enlarges the span of those already processed, and K is not recomputed
//     after a sample that adds no module (it is unchanged).
//     In the second case K-side equations are built (with the
//     SAME bases w1_matrix, Isom1, w2_matrix, Isom2 as on the G side) and
//     their normalised variety V_K is computed. V_K is a subset of V_G;
//     the submodules for the points of V_G \ V_K (with ExclusionRule, only
//     those given by SpanPoints, taking V_K as covered) are added, and
//     then K is the closure of G (paper, Lemma 3.10 and Sec 3.4, Step 5).
//     If |K| (known from LMGOrder during sampling) exceeds MaxOrderForExt,
//     no presentation of K is attempted, and the points of V_G are
//     processed as above if V_G is listed.
//     If the equations of V_K and V_G span the same space of bilinear
//     forms, then V_K = V_G, and V_K is not listed (SameSpan).
//  5. If V_G would need too much enumeration (EnumerationLimit), it is not
//     listed: points are sampled directly (RandomVarietyPoint), and the
//     completion step succeeds only if SameSpan holds.

import "basics.m": SubmodulesToSubspaces, PrepareModule;
import "semisimple.m": SemisimpleCase;
import "modextfns.m": IdentifyModuleExtension, MHomOnExt, NHomOnExt;

// =====================================================================
// Bases: the action of a primitive element of the splitting field, and
// isomorphisms from the first summand to the others; the submodule [lambda]
// =====================================================================

// identify matrix corresponding to action of w, primitive element
// for absolute field  

function ConstructBasis (Q, IQ)

   A := IQ[1];
   m := #IQ;

   // s is element of splitting field, it need not have desired order 
   f, s, e := IsAbsolutelyIrreducible (A);
   if f then 
      s := Identity (ActionGroup (A));
      e := 1;
   end if;
   H := ActionGroup (A);
   assert forall{i: i in [1..Ngens (H)] | H.i * s eq s * H.i};

   d := Dimension (A); F := BaseRing (A); q := #F; 
   E := GF (q^e); w := PrimitiveElement (E);

   // find element of order #E - 1
   if Order (s) ne #E - 1  then
      MA := sub<MatrixAlgebra (F, d) | s>;
      assert exists(s){s: s in MA | s ne 0 and Order (s) eq #E - 1};
   end if;
   assert Order (s) eq #E - 1;

   K, gamma := AbsoluteRepresentation (A); 
   dK := Dimension (K); 
   // matrix for w 
   a := GL(dK, E) ! ScalarMatrix (dK, w);
   for i in [1..#E - 1] do
      b := gamma (s^i);
      if b eq a then 
         power := i;
         break i;
      end if;
   end for;
   w_matrix := s^power;
   assert gamma (w_matrix) eq a;

   // normalise type: s (hence w_matrix) may come back as GrpMatElt
   // or AlgMatElt (the MA-search branch); force type to be AlgMatElt 
   w_matrix := MatrixAlgebra (F, d) ! w_matrix;

   L := []; Isom := [];
   cent := [];
   for i in [1..m] do
      flag, c := IsIsomorphic (A, IQ[i]);
      assert flag;
      B := Basis (IQ[i]);
      ImB := [b * c: b in B];
      ImB := [Q ! x: x in ImB];
      Append (~L, ImB);
      Append (~cent, c^-1 * w_matrix * c);
      Append (~Isom, c);
   end for;

   return DiagonalJoin (cent), w_matrix, L, Isom, E;
end function;

function Alambda_Module (Q, IQ, Isom, CP, w_matrix)
   V := VectorSpace (Q);
   A := IQ[1];
   m := #IQ;
   K, gamma := AbsoluteRepresentation (A); 
   E := BaseRing (K);
   w := PrimitiveElement (E);
   dK := Dimension (K); 
   V := VectorSpace (E, dK);
   B := Basis (A); 
   Alambda := []; L_Hom := []; Decomp := [];
   Lambdas := [];
   for cp in CP do
      Lambda := [x : x in cp];
      if forall{x: x in Lambda | x eq 0} then continue cp; end if;
      Append (~Lambdas, Lambda);
      I := []; decomp := [];
      for k in [1..#B] do
         b := B[k]; 
         image := [* *]; l_hom := [];
         for i in [1..#Lambda] do 
            lambda := Lambda[i];
            if lambda eq 0 then 
               mat := 0 * w_matrix;
            else 
               pow := Log (w, lambda);
               mat := w_matrix^pow;
            end if;
            im := IQ[i]!Eltseq (b * mat * Isom[i]);
            Append (~l_hom, mat * Isom[i]);
            Append (~image, im);
         end for;
         // l_hom := HorizontalJoin (l_hom);
         Append (~decomp, image);
         new := &+[x : x in image];
         Append (~I, new);
         if k eq 1 then Append (~L_Hom, l_hom); end if;
      end for;
      Append (~Decomp, decomp);
      Append (~Alambda, I);
   end for;
   Alambda := [sub<Q | lambda>: lambda in Alambda];
   Alambda := [x : x in Alambda | Dimension (x) ne 0];
   return Alambda, L_Hom, Lambdas;
end function;

// =====================================================================
// Equations
//
// Mamb is the ambient module (for G, or for K), Qmod = Mamb/Jmod with
// projection projmod, IQlist and IJlist the summands of Qmod and Jmod.
// The bases (w1_matrix, Isom1, E1, w2_matrix, Isom2, E2) come from
// ConstructBasis on the G side and MUST be reused unchanged on the K side,
// so that the G- and K-side equations use the same coordinates.
// The action group of Mamb must already have been prepared (PrepareModule).
// Returns d matrices of size m*e x n*f, where d = dim Ext(A,B).
// =====================================================================

function BuildHomJHomQEquations (Mamb, Qmod, projmod, Jmod,
      IQlist, IJlist, w1_matrix, Isom1, E1, w2_matrix, Isom2, E2)

   m := #IQlist;  n := #IJlist;
   assert m ge 1 and n ge 1;

   A := IQlist[1];  B := IJlist[1];
   F := BaseRing (Mamb);
   e := Degree (E1) div Degree (F);
   f := Degree (E2) div Degree (F);
   dA := Dimension (A);

   inj := Morphism (Jmod, Mamb);

   // Ext(A, B) and the actions on it of the primitive elements of
   // E1 = End(A) (by pullback) and E2 = End(B) (by pushout)
   extAB, rhoAB := Ext (A, B);
   d := Degree (extAB);
   // The actions of E1 on lambda and of E2 on mu are needed only if m > 1,
   // respectively n > 1: if n = 1, then mu is normalised to (1, 0, ..., 0),
   // so only the columns with s = 0 matter, and the others are left zero
   // (on the G side and the K side alike, so that SameSpan compares like
   // with like). This matters for K: if n = 1 and B is not absolutely
   // irreducible, then End_K(B) may be smaller than End_G(B) (paper,
   // Lemma 2.8), and w2 need not be a K-endomorphism of B.
   er := m gt 1 select e - 1 else 0;
   fr := n gt 1 select f - 1 else 0;
   MA := MatrixAlgebra (F, d);
   T1 := er gt 0 select MA ! MHomOnExt (AHom (A, A) ! w1_matrix, A, A, B, extAB, rhoAB, extAB, rhoAB)
                  else Identity (MA);
   T2 := fr gt 0 select MA ! NHomOnExt (AHom (B, B) ! w2_matrix, A, B, B, extAB, rhoAB, extAB, rhoAB)
                  else Identity (MA);
   assert T1 * T2 eq T2 * T1;

   // for each j: S_j, the sum of the summands of Jmod other than B_j;
   // C_j = Jmod / S_j; and psi_j : B -> B_j -> C_j (a matrix)
   spaces := [* *];  Cs := [* *];  incmaps := [* *];  psis := [* *];
   for j in [1..n] do
      if n eq 1 then
         space := sub< Jmod | >;
      else
         space := &+[IJlist[k] : k in [1..n] | k ne j];
      end if;
      C, incmap := quo < Jmod | space >;
      restrict_mat := Matrix ([ Eltseq (incmap (Jmod!b)) : b in Basis (IJlist[j]) ]);
      Append (~spaces, space);
      Append (~Cs, C);
      Append (~incmaps, incmap);
      Append (~psis, Isom2[j] * restrict_mat);
   end for;

   // The component of the class of the extension Mamb (of Jmod by Qmod)
   // for the pair (i, j), as an element of Ext(A, B): X_ij = W_i / S_j,
   // where W_i is the inverse image of A_i = IQlist[i] in Mamb, is an
   // extension of C_j by A_i (pull back to A_i, push out to C_j); composing
   // its projection with A_i -> A (the inverse of Isom1[i]) and its
   // injection with psi_j : B -> C_j makes it an extension of B by A, whose
   // class is identified directly in Ext(A, B).
   mats := [ZeroMatrix (F, m * e, n * f) : k in [1..d]];
   for i in [1..m] do
      Ai := IQlist[i];
      Wi := Ai @@ projmod;
      phiInv := Isom1[i]^-1;
      for j in [1..n] do
         C := Cs[j];  incmap := incmaps[j];
         if Dimension (spaces[j]) eq 0 then
            Sij := sub< Wi | >;
         else
            Sij := sub< Wi | [Wi ! inj (Jmod ! v) : v in Basis (spaces[j])] >;
         end if;
         Xij, phi := quo< Wi | Sij >;
         P := Matrix (F, [Eltseq (Ai ! projmod (Mamb ! ((Xij.k) @@ phi))) :
                           k in [1..Dimension (Xij)]]) * phiInv;
         InjC := Matrix (F, [Eltseq (phi (Wi ! inj ((C.k) @@ incmap))) :
                              k in [1..Dimension (C)]]);
         projX := AHom (Xij, A) ! P;
         injX := AHom (B, Xij) ! (psis[j] * InjC);
         a_ij := IdentifyModuleExtension (Xij, A, B, projX, injX, extAB, rhoAB);

         for r in [0..er] do
            for s in [0..fr] do
               coords := Eltseq ((a_ij * T1^r) * T2^s);
               for k in [1..d] do
                  mats[k][(i - 1) * e + r + 1, (j - 1) * f + s + 1] := coords[k];
               end for;
            end for;
         end for;
      end for;
   end for;

   return mats;
end function;

// =====================================================================
// Normalised variety (paper, Sec 3.3). For 1 <= x <= m, 1 <= y <= n,
// lambda_i = 0 for i < x, lambda_x = 1 (as an element of E1, i.e. the
// coordinates of block x are 1, 0, ..., 0), and similarly for mu. Each
// pair ([lambda], [mu]) with lambda, mu non-zero occurs exactly once.
// =====================================================================

// The normalised variety of the bilinear equations lambda * mat * mu^tr = 0,
// mat in mats (matrices over F of size m*e by n*f): all (lambda, mu), in
// F-coordinates, such that the first non-zero block of lambda (blocks of
// size e) is (1, 0, ..., 0), and similarly for mu (blocks of size f).
// The equations are linear in each side, so the normalised vectors on the
// side with fewer of them are enumerated, and for each the normalised
// solutions on the other side are an affine space, found by linear algebra.
// A point is the sequence of coordinates of lambda, then mu.
//
// The variety may have many millions of points, so it is not listed: it is
// stored as its affine pieces, and points are produced from their index.
// A piece is a tuple <key, fixed, base, K, size>: fixed is the enumerated
// vector, the points are fixed together with base + (a combination of the
// rows of K), and key is a string identifying <fixed, x>, where x is the
// leading block of the solution.

// the normalised vectors of length k * b with blocks of size b
function NormalisedVectors (F, k, b)
   R := [];
   for x in [1..k] do
      for t in VectorSpace (F, (k - x) * b) do
         Append (~R, [F | 0 : i in [1..(x - 1) * b]] cat [F | 1] cat
                     [F | 0 : i in [2..b]] cat Eltseq (t));
      end for;
   end for;
   return R;
end function;

// the normalised solutions t (k blocks of size b) of t * C = 0, as affine
// pieces <x, base, K>: the solutions with leading block x are base + <K>
function NormalisedSolutions (F, k, b, C)
   N := BasisMatrix (Kernel (C));
   // a list, not a sequence: the matrices K have different numbers of rows
   R := [* *];
   if Nrows (N) eq 0 then return R; end if;
   for x in [1..k] do
      target := Vector (F, [F | 0 : i in [1..(x - 1) * b]] cat [F | 1] cat
                           [F | 0 : i in [2..b]]);
      NI := ColumnSubmatrix (N, 1, x * b);
      ok, a0, Ker := IsConsistent (NI, target);
      if not ok then continue; end if;
      Append (~R, <x, a0 * N, BasisMatrix (Ker) * N>);
   end for;
   return R;
end function;

NormVarRF := recformat< F, lamfirst, pieces, cum, size >;

function NormalisedVariety (F, m, n, e, f, mats)
   if #mats eq 0 then
      eqs := [ZeroMatrix (F, m * e, n * f)];
   else
      eqs := [Matrix (F, mat) : mat in mats];
   end if;
   nlambda := &+[#F^(e * (m - x)) : x in [1..m]];
   nmu := &+[#F^(f * (n - y)) : y in [1..n]];
   pieces := [* *];   // a list: the pieces have matrices of different sizes
   if nmu le nlambda then
      // enumerate mu; the equations in lambda have columns mat * mu^tr
      lamfirst := true;
      for mu in NormalisedVectors (F, n, f) do
         muv := Matrix (F, n * f, 1, mu);
         C := HorizontalJoin ([mat * muv : mat in eqs]);
         for P in NormalisedSolutions (F, m, e, C) do
            Append (~pieces, <Sprint (<mu, P[1]>), mu, P[2], P[3], #F^Nrows (P[3])>);
         end for;
      end for;
   else
      // enumerate lambda; the equations in mu have columns (lambda * mat)^tr
      lamfirst := false;
      for lambda in NormalisedVectors (F, m, e) do
         lv := Matrix (F, 1, m * e, lambda);
         C := HorizontalJoin ([Transpose (lv * mat) : mat in eqs]);
         for P in NormalisedSolutions (F, n, f, C) do
            Append (~pieces, <Sprint (<lambda, P[1]>), lambda, P[2], P[3], #F^Nrows (P[3])>);
         end for;
      end for;
   end if;
   cum := [0];
   for P in pieces do Append (~cum, cum[#cum] + P[5]); end for;
   return rec< NormVarRF | F := F, lamfirst := lamfirst, pieces := pieces,
                           cum := cum, size := cum[#cum] >;
end function;

// the point of the affine piece P with index j, 0 <= j < #P
function PiecePoint (F, lamfirst, P, j)
   v := P[3];
   if Nrows (P[4]) gt 0 then
      els := [x : x in F];
      q := #F;
      c := [];
      for i in [1..Nrows (P[4])] do
         Append (~c, els[j mod q + 1]);
         j div:= q;
      end for;
      v +:= Vector (F, c) * P[4];
   end if;
   return lamfirst select Eltseq (v) cat P[2] else P[2] cat Eltseq (v);
end function;

// the point of V with index idx, 1 <= idx <= V`size
function VarietyPoint (V, idx)
   // binary search for the piece containing idx
   lo := 1;  hi := #V`pieces;
   while lo lt hi do
      mid := (lo + hi) div 2;
      if V`cum[mid + 1] ge idx then hi := mid; else lo := mid + 1; end if;
   end while;
   return PiecePoint (V`F, V`lamfirst, V`pieces[lo], idx - V`cum[lo] - 1);
end function;

// the indices of the points of VG that are not in VK, where VK is a subset
// of VG computed with the same enumerated side. Pieces with the same key
// are affine spaces, one inside the other, so they are equal if they have
// the same size; only the points of the other pieces are examined.
function VarietyDifference (VG, VK)
   F := VG`F;
   A := AssociativeArray ();
   for P in VK`pieces do A[P[1]] := P; end for;
   missing := {};
   for i in [1..#VG`pieces] do
      P := VG`pieces[i];
      ok, PK := IsDefined (A, P[1]);
      if ok and PK[5] eq P[5] then continue; end if;
      for j in [0..P[5] - 1] do
         if ok then
            v := PiecePoint (F, VG`lamfirst, P, j);
            w := VG`lamfirst select Vector (F, v[1..Ncols (P[3])])
                 else Vector (F, v[#P[2] + 1..#v]);
            if Nrows (PK[4]) eq 0 then
               if w eq PK[3] then continue; end if;
            elif w - PK[3] in RowSpace (PK[4]) then
               continue;
            end if;
         end if;
         Include (~missing, VG`cum[i] + j + 1);
      end for;
   end for;
   return missing;
end function;

// the number of normalised vectors of length k * b with blocks of size b
function NumberOfNormalisedVectors (F, k, b)
   return &+[#F^(b * (k - x)) : x in [1..k]];
end function;

// a random normalised vector of length k * b, chosen uniformly
function RandomNormalisedVector (F, k, b)
   r := Random (1, NumberOfNormalisedVectors (F, k, b));
   x := 1;
   while r gt #F^(b * (k - x)) do
      r -:= #F^(b * (k - x));
      x +:= 1;
   end while;
   return [F | 0 : i in [1..(x - 1) * b]] cat [F | 1] cat [F | 0 : i in [2..b]] cat
          [Random (F) : i in [1..(k - x) * b]];
end function;

// A random point of the normalised variety of the equations mats, found
// without listing the variety: choose a random normalised vector on the
// side with fewer of them, and a random normalised solution on the other.
// The points are not uniformly distributed, but this does not matter for
// sampling. Return false if no point is found in Tries attempts.
function RandomVarietyPoint (F, m, n, e, f, mats : Tries := 1000)
   if #mats eq 0 then
      eqs := [ZeroMatrix (F, m * e, n * f)];
   else
      eqs := [Matrix (F, mat) : mat in mats];
   end if;
   lamfirst := NumberOfNormalisedVectors (F, n, f) le NumberOfNormalisedVectors (F, m, e);
   for t in [1..Tries] do
      if lamfirst then
         fixed := RandomNormalisedVector (F, n, f);
         C := HorizontalJoin ([mat * Matrix (F, n * f, 1, fixed) : mat in eqs]);
         pieces := NormalisedSolutions (F, m, e, C);
      else
         fixed := RandomNormalisedVector (F, m, e);
         lv := Matrix (F, 1, m * e, fixed);
         C := HorizontalJoin ([Transpose (lv * mat) : mat in eqs]);
         pieces := NormalisedSolutions (F, n, f, C);
      end if;
      if #pieces eq 0 then continue; end if;
      sizes := [#F^Nrows (P[3]) : P in pieces];
      r := Random (1, &+sizes);
      i := 1;
      while r gt sizes[i] do r -:= sizes[i]; i +:= 1; end while;
      P := pieces[i];
      return true, PiecePoint (F, lamfirst, <"", fixed, P[2], P[3], sizes[i]>,
                               Random (0, sizes[i] - 1));
   end for;
   return false, [F | ];
end function;

// The equations of V_G are linear combinations of those of V_K, since
// restriction takes beta_ij to alpha_ij. So if the two sets of equations
// span the same space of bilinear forms, then V_K = V_G.
function SameSpan (F, mats, mats_K)
   rows := func< L | #L eq 0 select 0 else
                Rank (Matrix (F, [Eltseq (Matrix (F, x)) : x in L])) >;
   return rows (mats_K) eq rows (mats) and
          rows (mats_K) eq rows (mats cat mats_K);
end function;

// [mu]^perp: the sum of the [nu] with sum_j mu_j nu_j = 0
function TwistedPerp (J, IJ, Isom2, w2_matrix, E2, n, mu)
   Mmu := KMatrixSpace (E2, 1, n) ! [mu[j] : j in [1..n]];
   NS := Nullspace (Transpose (Mmu));
   pieces := [];
   for nu in Basis (NS) do
      AL := Alambda_Module (J, IJ, Isom2, [Eltseq (nu)], w2_matrix);
      if #AL gt 0 then Append (~pieces, AL[1]); end if;
   end for;
   // n = 1: [mu]^perp is the zero submodule
   if #pieces eq 0 then return sub< J | >; end if;
   return &+pieces;
end function;

// dense sets of submodules of J, and inverse images of those of M/J
function RestSpaces_General (M, Q, proj, J, inc)
   _, E := SemisimpleCase (J);
   E := [inc (e): e in E];
   _, D := SemisimpleCase (Q);
   D := [x @@ proj: x in D];
   return SubmodulesToSubspaces (M, D) cat SubmodulesToSubspaces (M, E), E, D;
end function;

// =====================================================================
// The homogeneous case
// =====================================================================

// ---------------------------------------------------------------------
// Reduction (paper, Lemma 3.10 and Sec 3.4; option ExclusionRule). Write a point
// p = (lambda, mu) of V_G in F-coordinates, and let o(p) = lambda^tr * mu,
// an (m e) x (n f) matrix; the equations of V_G are <mat, o(p)> = 0 for mat
// in mats. If S is a set of points of V_G such that the o(p) for p in S
// span the same space as the o(p) for all p in V_G, and one (lambda,
// mu)-module is preserved for each point of S, then the K-side equations
// vanish on every o(p), p in V_G, so V_K = V_G (Lemmas 3.8, 3.10). So only the
// points of such an S need be processed. Since span(mats) annihilates
// every o(p), the span has dimension at most target = m e n f - rank(mats);
// if the span of the o(p) for the points processed reaches target, then
// V_K = V_G without computing Ext_K.
// ---------------------------------------------------------------------

// o(p) as a sequence, row by row; p has m e coordinates for lambda first
function OuterVector (F, me, v)
   return Eltseq (Matrix (F, me, 1, v[1..me]) * Matrix (F, 1, #v - me, v[me + 1..#v]));
end function;

// the points of a piece P of the listed variety V whose o(p) span those of
// all points of P
function PieceCandidates (V, P)
   return [V`lamfirst select Eltseq (c) cat P[2] else P[2] cat Eltseq (c) :
           c in [P[3]] cat [P[3] + P[4][i] : i in [1..Nrows (P[4])]]];
end function;

// Points of the listed variety VG whose o(p), together with those of all
// points of VK (a listed subvariety, or false), span the o(p) for all points
// of VG. Stop when the span reaches dimension target; if more than maxPts
// points are needed, return false as second value.
function SpanPoints (VG, VK, me, target, maxPts)
   F := VG`F;
   if #VG`pieces eq 0 then return [], true; end if;
   U := VectorSpace (F, #OuterVector (F, me, PieceCandidates (VG, VG`pieces[1])[1]));
   Sp := sub< U | >;
   if Type (VK) ne BoolElt then
      for P in VK`pieces do
         for v in PieceCandidates (VK, P) do
            o := U ! OuterVector (F, me, v);
            if o notin Sp then Sp +:= sub< U | o >; end if;
         end for;
      end for;
   end if;
   pts := [];
   for P in VG`pieces do
      if Dimension (Sp) eq target then break; end if;
      for v in PieceCandidates (VG, P) do
         o := U ! OuterVector (F, me, v);
         if o notin Sp then
            Sp +:= sub< U | o >;
            Append (~pts, v);
            if #pts gt maxPts then return pts, false; end if;
         end if;
      end for;
   end for;
   return pts, true;
end function;

// EnumerationLimit: V_G is listed only if the smaller of the numbers of
// normalised lambda and mu is at most this; otherwise its points are
// sampled directly, and V_K = V_G is decided by SameSpan.
// ExclusionRule: process only points given by SpanPoints (see above).
// MaxOrderForExt: in the completion step, no presentation of K (and so no
// Ext_K) is attempted if |K| exceeds this; the remaining points of V_G are
// processed instead. (For very large K, constructing a base can take
// practically forever.)
function HomJHomQCase_General (M : MaxBasicOrbit := 10^6,
      SmallVarietyLimit := -1, LargeVarietyLimit := 100000,
      SolutionsLimit := 50, FractionOfOriginal := 0.05, StabilityCount := 2,
      EnumerationLimit := 10^5, ExclusionRule := true, MaxOrderForExt := 10^50)

   vprint Dense, 2: "Homogeneous case: BSGS and presentation (PrepareModule)";
   success, M := PrepareModule (M: MaxBasicOrbit := MaxBasicOrbit);
   if not success then error "Basic orbits of the action group are too large"; end if;

   J := JacobsonRadical (M);
   inj := Morphism (J, M);
   Q, proj := quo< M | J>;
   IQ := IndecomposableSummands (Q);
   IJ := IndecomposableSummands (J);
   m := #IQ;  n := #IJ;
   assert m gt 1 and n ge 1;
   vprintf Dense, 2: "Homogeneous case: m = %o, n = %o, dim A = %o, dim B = %o\n",
      m, n, Dimension (IQ[1]), Dimension (IJ[1]);

   // 1. dense sets of J and of Q
   S, E, D := RestSpaces_General (M, Q, proj, J, inj);

   // 2. G-side equations and normalised variety
   _, w1_matrix, _, Isom1, E1 := ConstructBasis (Q, IQ);
   _, w2_matrix, _, Isom2, E2 := ConstructBasis (J, IJ);
   F := BaseRing (M);
   e := Degree (E1) div Degree (F);
   f := Degree (E2) div Degree (F);

   vprint Dense, 2: "Homogeneous case: Ext equations";
   mats := BuildHomJHomQEquations (M, Q, proj, J, IQ, IJ,
                   w1_matrix, Isom1, E1, w2_matrix, Isom2, E2);
   vprintf Dense, 2: "Homogeneous case: variety (%o + %o coordinates, %o equations)\n",
      m * e, n * f, #mats;
   Nmin := Minimum (NumberOfNormalisedVectors (F, m, e), NumberOfNormalisedVectors (F, n, f));
   listed := Nmin le EnumerationLimit;
   if listed then
      V := NormalisedVariety (F, m, n, e, f, mats);
      nV := V`size;
      vprintf Dense, 1: "Homogeneous case: m = %o, n = %o, normalised variety V_G has %o points\n", m, n, nV;
   else
      // V_G is not listed; its points are sampled directly
      V := false;   // not used, but ProcessIndices refers to it
      nV := -1;
      vprintf Dense, 1: "Homogeneous case: m = %o, n = %o, %o normalised vectors; V_G is not listed\n", m, n, Nmin;
   end if;

   // 3. submodules from points of V
   w1 := PrimitiveElement (E1);
   w2 := PrimitiveElement (E2);

   // the reduction: points whose modules imply the rest (see SpanPoints)
   rankC := #mats eq 0 select 0 else
            Rank (Matrix (F, [Eltseq (Matrix (F, x)) : x in mats]));
   target := m * e * n * f - rankC;
   ExclPts := function (VG, VK, maxPts)
      return SpanPoints (VG, VK, m * e, target, maxPts);
   end function;
   Ulist := {};
   U_isom := {};
   first := IsIsomorphic (IQ[1], IJ[1]);

   // the elements of idxSet are indices of points of V, or points
   ProcessIndices := procedure (idxSet, ~Ulist, ~U_isom, ~first)
      for idx in idxSet do
         v := Type (idx) eq RngIntElt select VarietyPoint (V, idx) else idx;
         lambda := [E1 ! &+[v[(i - 1) * e + r + 1] * w1^r : r in [0..e - 1]] : i in [1..m]];
         mu := [E2 ! &+[v[m * e + (j - 1) * f + s + 1] * w2^s : s in [0..f - 1]] : j in [1..n]];

         AL := Alambda_Module (Q, IQ, Isom1, [lambda], w1_matrix);
         if #AL eq 0 then "WARNING: empty [lambda] at point", idx; continue; end if;
         W := AL[1] @@ proj;
         mu_perp := TwistedPerp (J, IJ, Isom2, w2_matrix, E2, n, mu);
         Wp, phip := quo < W | mu_perp >;
         Jp := phip (J);
         flag, Up := IsDirectSummand (Wp, Jp);
         // by construction every point of V gives a split extension
         if not flag then "WARNING: non-split extension at point", idx; continue; end if;
         Include (~Ulist, Up @@ phip);

         // A iso B: a second complement, so that A and B become
         // isomorphic as K-modules (paper, Sec 3.3)
         if first then
            HomSpace := AHom (Up, Jp);
            repeat
               theta := Random (HomSpace);
            until theta ne Zero (HomSpace);
            U0 := sub< Wp | [w + w * theta : w in Basis (Up)] >;
            Include (~U_isom, U0 @@ phip);
            first := false;
         end if;
      end for;
   end procedure;

   CurrentK := function (Ulist, U_isom)
      return StabiliserOfSpaces (S cat
                SubmodulesToSubspaces (M, [x : x in Ulist join U_isom]));
   end function;

   // 4. process everything, or sample and then complete.
   // Sampling that reaches the completion step examines at least
   // (StabilityCount + 1) samples of up to SolutionsLimit points, and then
   // needs K and Ext for K. Processing the whole
   // variety avoids the cohomology of K, but gives a dense set of size #V.
   // Default (SmallVarietyLimit = -1): process everything only if #V is at
   // most 3 times the largest number of points sampling must process.
   // With ExclusionRule, the decision is based on the number of points
   // SpanPoints needs, not on #V: by default these are processed directly
   // only if there are at most (StabilityCount + 1) * SolutionsLimit of
   // them, the least number that sampling processes (paper, Sec 5);
   // SpanPoints stops as soon as it needs more. An explicit
   // SmallVarietyLimit >= 0 applies in both cases.
   if SmallVarietyLimit lt 0 then
      ruleLimit := (StabilityCount + 1) * SolutionsLimit;
      SmallVarietyLimit := 3 * (StabilityCount + 1) * SolutionsLimit;
   else
      ruleLimit := SmallVarietyLimit;
   end if;
   direct := false;
   if listed and ExclusionRule then
      pts, direct := ExclPts (V, false, ruleLimit);
   elif listed then
      direct := nV le SmallVarietyLimit;
   end if;
   if direct then
      vprint Dense, 1: "Process the points of V_G directly";
      if ExclusionRule then
         vprintf Dense, 1: "Reduction: %o of the %o points of V_G processed\n", #pts, nV;
         ProcessIndices (pts, ~Ulist, ~U_isom, ~first);
      else
         ProcessIndices ({1..nV}, ~Ulist, ~U_isom, ~first);
      end if;
   else
      used := {};   // indices of points of V, or points if V is not listed
      sampleSize := listed select Minimum (Ceiling (FractionOfOriginal * nV), SolutionsLimit)
                    else SolutionsLimit;
      if sampleSize le 1 then sampleSize := Minimum (nV, 10); end if;
      orderG := LMGOrder (ActionGroup (M));
      UlistSnapshot := Ulist;  U_isomSnapshot := U_isom;
      stableRuns := 0;  prevOrder := -1;
      nStab := 0;  nSkipped := 0;
      complete := false;
      // the span of the o(p) for the points processed (see SpanPoints)
      UO := VectorSpace (F, m * e * n * f);
      SpanS := sub< UO | >;

      repeat
         nremaining := listed select nV - #used else 1;
         if nremaining eq 0 then
            vprint Dense, 1: "Sampling: all points of V_G processed";
            complete := true;
            break;
         end if;
         // V may be very large, so draw indices rather than list them
         draw := {};
         if not listed then
            for i in [1..sampleSize] do
               ok, pt := RandomVarietyPoint (F, m, n, e, f, mats);
               if ok and pt notin used then Include (~draw, pt); end if;
            end for;
            if #draw eq 0 then
               error "Homogeneous case: no new point of V_G found by sampling";
            end if;
         elif nremaining le 2 * sampleSize then
            remaining := {1..nV} diff used;
            for i in [1..Minimum (sampleSize, nremaining)] do
               pick := Random (remaining);
               Include (~draw, pick);
               Exclude (~remaining, pick);
            end for;
         else
            while #draw lt sampleSize do
               pick := Random (1, nV);
               if pick notin used then Include (~draw, pick); end if;
            end while;
         end if;
         used join:= draw;
         if ExclusionRule then
            // process only the points whose o(p) enlarge the span: if o(p)
            // is in the span, then p is in V_K for the current K (paper,
            // Lemma 3.10), so its module cannot reduce K
            newPts := [];
            for idx in draw do
               v := Type (idx) eq RngIntElt select VarietyPoint (V, idx) else idx;
               o := UO ! OuterVector (F, m * e, v);
               if o notin SpanS then
                  SpanS +:= sub< UO | o >;
                  Append (~newPts, idx);
               end if;
            end for;
            ProcessIndices (newPts, ~Ulist, ~U_isom, ~first);
            vprintf Dense, 2: "Sampled %o points, %o enlarge the span (dimension %o of at most %o)\n",
               #draw, #newPts, Dimension (SpanS), target;
            if Dimension (SpanS) eq target then
               vprintf Dense, 1: "Sampling: after %o points, their outer products span a space of the largest possible dimension %o, so V_K = V_G\n", #used, target;
               UlistSnapshot := Ulist;  U_isomSnapshot := U_isom;
               complete := true;
               break;
            end if;
            // no new module, so K is unchanged and need not be recomputed
            unchanged := #newPts eq 0 and prevOrder ne -1;
         else
            ProcessIndices (draw, ~Ulist, ~U_isom, ~first);
            unchanged := false;
         end if;

         if unchanged then
            stableRuns +:= 1;
            nSkipped +:= 1;
         else
            newOrder := LMGOrder (CurrentK (Ulist, U_isom));
            nStab +:= 1;
            vprintf Dense, 2: "Sampled %o points, %o in all; |K| = %o\n", #draw, #used, newOrder;
            if newOrder eq orderG then
               vprintf Dense, 1: "Sampling: K = G after %o points\n", #used;
               UlistSnapshot := Ulist;  U_isomSnapshot := U_isom;
               complete := true;
               break;
            end if;
            if newOrder eq prevOrder then
               stableRuns +:= 1;
            else
               stableRuns := 0;
               UlistSnapshot := Ulist;  U_isomSnapshot := U_isom;
            end if;
            prevOrder := newOrder;
         end if;
      until stableRuns ge StabilityCount;
      vprintf Dense, 1: "Sampling: %o points sampled, %o stabiliser computations (%o skipped)\n",
         #used, nStab, nSkipped;

      // drop submodules from samples that did not change K
      Ulist := UlistSnapshot;  U_isom := U_isomSnapshot;

      if not complete then
         vprintf Dense, 1: "Sampling: K stable after %o points; completion step\n", #used;
         K := CurrentK (Ulist, U_isom);
         vprint Dense, 2: "Completion step: K-module";
         MK := GModule (K, [K.i : i in [1..Ngens (K)]]);
         JK := sub < MK | [MK!Eltseq (M!b) : b in Basis (J)] >;
         QK, projK := quo < MK | JK >;
         IQ_K := [sub < QK | [projK (MK!Eltseq (M!b)) : b in Basis (IQ[i] @@ proj)] >
                    : i in [1..m]];
         IJ_K := [sub < JK | [JK ! (MK!Eltseq (M!b)) : b in Basis (IJ[i])] >
                    : i in [1..n]];

         if prevOrder gt MaxOrderForExt then
            vprintf Dense, 1: "Completion step: |K| > %o, so no presentation of K is attempted\n",
               MaxOrderForExt;
            success := false;
         else
            vprint Dense, 2: "Completion step: PrepareModule for K";
            success, MK := PrepareModule (MK: MaxBasicOrbit := MaxBasicOrbit);
         end if;
         vprintf Dense, 2: "Completion step: PrepareModule %o\n", success select "succeeded" else "failed";
         if not success then
            if not listed then
               error "Homogeneous case: cannot construct the K-side equations, and V_G is too large to list";
            end if;
            if nV gt LargeVarietyLimit then
               error "Variety has size", nV, "LargeVarietyLimit = ", LargeVarietyLimit;
            end if;
            vprint Dense, 1: "Cannot construct the K-side equations; process all remaining points of V_G";
            if ExclusionRule then
               pts := ExclPts (V, false, Infinity ());
               vprintf Dense, 1: "Reduction: %o of the %o points of V_G processed\n", #pts, nV;
               ProcessIndices (pts, ~Ulist, ~U_isom, ~first);
            else
               ProcessIndices ({1..nV} diff used, ~Ulist, ~U_isom, ~first);
            end if;
         else
            vprint Dense, 2: "Completion step: Ext for K (BuildHomJHomQEquations)";
            mats_K := BuildHomJHomQEquations (MK, QK, projK, JK, IQ_K, IJ_K,
                         w1_matrix, Isom1, E1, w2_matrix, Isom2, E2);
            if SameSpan (F, mats, mats_K) then
               vprint Dense, 1: "The equations of V_K and V_G span the same space, so V_K = V_G";
            elif not listed then
               error "Homogeneous case: V_K may be smaller than V_G, and V_G has too many points to list;",
                     Nmin, "normalised vectors, EnumerationLimit =", EnumerationLimit;
            else
               VK := NormalisedVariety (F, m, n, e, f, mats_K);
               vprintf Dense, 1: "V_K has %o points; process the %o points of V_G not in V_K\n", VK`size, nV - VK`size;
               if VK`size lt nV then
                  if ExclusionRule then
                     pts := ExclPts (V, VK, Infinity ());
                     vprintf Dense, 1: "Reduction: %o of the %o points of V_G not in V_K processed\n",
                        #pts, nV - VK`size;
                     ProcessIndices (pts, ~Ulist, ~U_isom, ~first);
                  else
                     missing := VarietyDifference (V, VK);
                     ProcessIndices (missing, ~Ulist, ~U_isom, ~first);
                  end if;
               end if;
            end if;
         end if;
      end if;
   end if;

   mods := [x : x in Ulist] cat [x : x in U_isom];
   vprintf Dense, 1: "Homogeneous case: %o submodules from V_G, %o in all\n", #mods, #E + #D + #mods;
   mods := E cat D cat mods;
   spaces := SubmodulesToSubspaces (M, mods);
   return spaces, mods;
end function;
