freeze;

// loewy3.m -- MAIN ENTRY POINT: dense set of submodules for a module of
// arbitrary Loewy length (paper, Sec 4, Algorithm 1).
//
//    mods, spaces, K := DenseSubmodules (M);
//
// DenseSubmodules and VerifyDense are intrinsics; LoewyLength2 (main.m) and
// the functions it calls are internal. SetVerbose ("Dense", 1) reports the
// path through the algorithm.
//
// returns a dense set of G-submodules of M, as submodules (mods) and as
// subspaces of VectorSpace (M) (spaces), and K, the closure of G (the
// stabiliser of these subspaces). K is computed only if Closure is true;
// otherwise the third return value is unassigned. If M has Loewy length at
// most 2, the dense set is that of LoewyLength2 (M).
//
// Notation as in the paper. The state (S, K, D) is
//   S -- the subspaces constructed so far;
//   K -- the subgroup of GL(V) that preserves every element of S. K is not
//        constructed during the algorithm. If d = dim V is at most
//        InvariantTestLimit (default 64), a candidate is added only if it is
//        not invariant under the algebra A of matrices preserving every
//        element of S (K is the group of units of A, so an A-invariant space
//        is K-invariant); A has dimension of order d^2, so this is expensive
//        for large d. Otherwise every candidate is added: S remains dense
//        (a G-submodule that is already K-invariant does not change K), but
//        may be much larger. K itself (StabiliserOfSpaces) is constructed
//        once at the end if Closure is true.
//   D -- the largest term of the Jacobson series of M all of whose
//        G-submodules are known to be K-invariant.
// Process (U, flag): on return every G-submodule of U is K-invariant, and
// D = U if flag is false. flag is true if every G-submodule of J(U) is
// already known to be K-invariant.
//
// The loop over all irreducible submodules of U/J(U) is exponential in
// the multiplicities of the homogeneous components (paper, Sec 1); the
// number of such submodules is checked against MaxIrreducibles first.

import "basics.m": SubmodulesToSubspaces, MyHomogeneousComponents;
import "main.m": LoewyLength2;

// subspace of V = VectorSpace (M) spanned by the submodule U of M
function ModuleToSpace (M, U)
   V := VectorSpace (M);
   return sub< V | [V ! Eltseq (M ! b) : b in Basis (U)] >;
end function;

// Linear equations, in the d^2 entries of X in row-major order, for
// W * X <= W: u * X * c = 0 for u in a basis of W and c in a basis of the
// annihilator of W. The coefficient vector of u * X * c is u (x) c.
function InvariantEquations (W)
   V := Generic (W);
   U := BasisMatrix (W);
   C := BasisMatrix (NullspaceOfTranspose (U));
   if Nrows (U) eq 0 or Nrows (C) eq 0 then
      return ZeroMatrix (BaseRing (V), 0, Dimension (V)^2);
   end if;
   return KroneckerProduct (U, C);
end function;

// A is given by a basis matrix BA whose rows are the matrices of the
// algebra in row-major order; full is true if A is still the full matrix
// algebra (BA is then not used).
function IsAInvariant (full, BA, W)
   E := InvariantEquations (W);
   if Nrows (E) eq 0 then return true; end if;
   if full then return false; end if;
   return IsZero (BA * Transpose (E));
end function;

// A basis (rows in row-major order) of the algebra of matrices X with
// W * X <= W. If B is a basis of V whose first r = dim W rows are a basis
// of W, these are the matrices B^-1 Y B with Y[a, b] = 0 for a <= r < b,
// so the basis consists of the outer products of column a of B^-1 and
// row b of B for the other pairs (a, b): no linear equations are solved.
function StabiliserAlgebraBasis (W)
   V := Generic (W);
   d := Dimension (V);
   r := Dimension (W);
   F := BaseRing (V);
   B := MatrixAlgebra (F, d) !
           &cat[Eltseq (v) : v in ExtendBasis ([V ! b : b in Basis (W)], V)];
   Ct := Transpose (B^-1);       // row a is column a of B^-1
   return VerticalJoin (
      KroneckerProduct (RowSubmatrix (Ct, 1, r), RowSubmatrix (B, 1, r)),
      KroneckerProduct (RowSubmatrix (Ct, r + 1, d - r), B));
end function;

// Cut the algebra (full, BA) down to the matrices that also preserve W;
// changed is false if every element of the algebra already preserves W
// (then only one matrix product is needed)
procedure CutAlgebra (~full, ~BA, W, ~changed)
   changed := false;
   E := InvariantEquations (W);
   if Nrows (E) eq 0 then return; end if;
   changed := true;
   if full then
      BA := StabiliserAlgebraBasis (W);
      full := false;
      return;
   end if;
   T := BA * Transpose (E);
   if IsZero (T) then changed := false; return; end if;
   BA := BasisMatrix (Nullspace (T)) * BA;
end procedure;

// dimension of the algebra of matrices preserving every subspace in spaces
function SpacesAlgebraDimension (spaces)
   if #spaces eq 0 then return -1; end if;
   V := Generic (spaces[1]);
   full := true;
   BA := ZeroMatrix (BaseRing (V), 0, Dimension (V)^2);
   changed := false;
   for W in spaces do CutAlgebra (~full, ~BA, W, ~changed); end for;
   return full select Dimension (V)^2 else Nrows (BA);
end function;

// the spaces in decreasing order of dim W * (d - dim W), the number of
// equations for W: the first cut is the cheapest (StabiliserAlgebraBasis),
// so it should remove the most, and later cuts then work with a smaller
// algebra
function OrderForCutting (spaces)
   if #spaces le 1 then return spaces; end if;
   d := Dimension (Generic (spaces[1]));
   keys := [-Dimension (W) * (d - Dimension (W)) : W in spaces];
   S := spaces;
   ParallelSort (~keys, ~S);
   return S;
end function;

// SAdjoin, for a sequence of subspaces: add those that are not invariant
// under the current algebra, and cut the algebra down accordingly.
// S is a list [* *]: a non-empty sequence of subspaces does not accept
// further subspaces via Append. Every space is rewritten as a subspace of V.
// If Test is false, every space is added (unless already in S): the
// test only keeps S small, and S remains dense without it.
procedure AdjoinSpaces (V, ~S, ~full, ~BA, new : Test := true)
   changed := false;
   for W0 in (Test select OrderForCutting (new) else new) do
      W := sub< V | [V ! Eltseq (w) : w in Basis (W0)] >;
      if not Test then
         if forall{X : X in S | X ne W} then Append (~S, W); end if;
         continue;
      end if;
      CutAlgebra (~full, ~BA, W, ~changed);
      if changed then Append (~S, W); end if;
   end for;
end procedure;

// number of irreducible submodules of the semisimple module Q
// Q is semisimple, and DQ a submodule of Q. Return the number of irreducible
// submodules of Q, the number of those not contained in DQ, and the
// homogeneous components of Q (as submodules) that are not contained in DQ.
// A homogeneous component S^m with End(S) = GF(q^e) has
// (q^(e m) - 1)/(q^e - 1) irreducible submodules, and if it meets DQ in S^k,
// then all but (q^(e k) - 1)/(q^e - 1) of them lie outside DQ.
function IrreducibleSubmodulesOutside (Q, DQ)
   q := #BaseRing (Q);
   N := func< e, m | (q^(e * m) - 1) div (q^e - 1) >;
   total := 0;
   outside := 0;
   comps := [* *];
   for H in MyHomogeneousComponents (Q) do
      e := Dimension (EndomorphismAlgebra (H[1]));
      m := #H;
      Hsum := &+[X : X in H];
      k := Dimension (Hsum meet DQ) div Dimension (H[1]);
      total +:= N (e, m);
      if k lt m then
         outside +:= N (e, m) - N (e, k);
         Append (~comps, Hsum);
      end if;
   end for;
   return total, outside, comps;
end function;

// Algorithm 1 of the paper
procedure ProcessLL (M, U, flag, ~S, ~full, ~BA, ~D, ~ncalls : SmallVarietyLimit := -1,
      LargeVarietyLimit := 100000, MaxIrreducibles := 10^4, InvariantTest := false,
      ExclusionRule := true)

   ncalls +:= 1;

   // U has Loewy length at most 2 if and only if J(J(U)) = 0
   JU := JacobsonRadical (U);
   if Dimension (JacobsonRadical (JU)) eq 0 then
      // L2(U): dense set of U, then SAdjoin each element
      spaces, mods := LoewyLength2 (U : ComputeStab := false,
         SmallVarietyLimit := SmallVarietyLimit,
         LargeVarietyLimit := LargeVarietyLimit, ExclusionRule := ExclusionRule);
      AdjoinSpaces (VectorSpace (M), ~S, ~full, ~BA, SubmodulesToSubspaces (M, mods) :
         Test := InvariantTest);
      if not flag then D := U; end if;
      return;
   end if;

   if not flag then
      $$ (M, JU, false, ~S, ~full, ~BA, ~D, ~ncalls : SmallVarietyLimit := SmallVarietyLimit,
          LargeVarietyLimit := LargeVarietyLimit, MaxIrreducibles := MaxIrreducibles,
          InvariantTest := InvariantTest, ExclusionRule := ExclusionRule);
   end if;

   Q, proj := quo< U | JU >;
   if IsIrreducible (Q) then
      AdjoinSpaces (VectorSpace (M), ~S, ~full, ~BA, [ModuleToSpace (M, U)] :
         Test := InvariantTest);
      if not flag then D := U; end if;
      return;
   end if;

   // DQ = (U meet D)/J(U): a submodule of Q, since J(U) <= D. An irreducible
   // submodule A of Q need be considered only if A is not contained in DQ;
   // a homogeneous component of Q contained in DQ is skipped entirely.
   DV := ModuleToSpace (M, D);
   UD := ModuleToSpace (M, U) meet DV;
   DQ := sub< Q | [proj (U ! (M ! Eltseq (v))) : v in Basis (UD)] >;
   nirr, nout, comps := IrreducibleSubmodulesOutside (Q, DQ);
   if GetVerbose ("Dense") ge 1 then
      printf "Loewy length %o, dimension %o: %o irreducible submodules of U/J(U), %o not in (U meet D)/J(U)\n",
         LoewyLength (U), Dimension (U), nirr, nout;
   end if;
   if nout gt MaxIrreducibles then
      error "U / J(U) has", nout, "irreducible submodules not in (U meet D)/J(U); MaxIrreducibles =",
            MaxIrreducibles;
   end if;

   for H in comps do
      for B in MinimalSubmodules (H) do
         A := sub< Q | [Q ! b : b in Basis (B)] >;
         if Dimension (A meet DQ) eq Dimension (A) then continue; end if;
         X := A @@ proj;
         $$ (M, X, true, ~S, ~full, ~BA, ~D, ~ncalls : SmallVarietyLimit := SmallVarietyLimit,
             LargeVarietyLimit := LargeVarietyLimit, MaxIrreducibles := MaxIrreducibles,
             InvariantTest := InvariantTest, ExclusionRule := ExclusionRule);
      end for;
   end for;

   if not flag then D := U; end if;
end procedure;

intrinsic DenseSubmodules (M :: ModGrp : Closure := false,
      SmallVarietyLimit := -1, LargeVarietyLimit := 100000,
      MaxIrreducibles := 10^4, InvariantTestLimit := 64,
      ExclusionRule := true) -> SeqEnum, SeqEnum, GrpMat
{A dense set of G-submodules of the G-module M, as a sequence of submodules
and as a sequence of subspaces of VectorSpace (M); if Closure is true, also
the closure of G, the stabiliser of these subspaces. If M has Loewy length
> 2 and dimension at most InvariantTestLimit, a candidate is added only if it
is not invariant under the stabiliser of the spaces found so far; this gives
a smaller set, but its cost grows rapidly with the dimension of M. Set
InvariantTestLimit to 0 never to apply the test. If ExclusionRule is true (the
default), then where the points of a variety V_G would be processed one by one,
only points whose outer products span those of all points of V_G are
processed; their (lambda, mu)-modules imply the rest}

   l := LoewyLength (M);
   vprintf Dense, 1: "DenseSubmodules: dimension %o, Loewy length %o\n", Dimension (M), l;
   if l le 2 then
      mods, spaces := LoewyLength2 (M : SmallVarietyLimit := SmallVarietyLimit,
         LargeVarietyLimit := LargeVarietyLimit, ExclusionRule := ExclusionRule);
      if Closure then
         return mods, spaces, StabiliserOfSpaces (spaces);
      end if;
      return mods, spaces, _;
   end if;

   S := [* *];
   full := true;
   BA := ZeroMatrix (BaseRing (M), 0, Dimension (M)^2);
   D := sub< M | >;
   ncalls := 0;
   test := Dimension (M) le InvariantTestLimit;
   vprintf Dense, 1: "DenseSubmodules: invariance test %o\n", test select "on" else "off";
   ProcessLL (M, M, false, ~S, ~full, ~BA, ~D, ~ncalls : SmallVarietyLimit := SmallVarietyLimit,
      LargeVarietyLimit := LargeVarietyLimit, MaxIrreducibles := MaxIrreducibles,
          InvariantTest := test, ExclusionRule := ExclusionRule);
   assert Dimension (D) eq Dimension (M);
   vprintf Dense, 1: "DenseSubmodules: %o sections processed, %o subspaces in the dense set\n",
      ncalls, #S;
   spaces := [x : x in S];
   mods := [sub< M | [M ! Eltseq (v) : v in Basis (W)] > : W in spaces];
   if Closure then
      return mods, spaces, StabiliserOfSpaces (spaces);
   end if;
   return mods, spaces, _;
end intrinsic;

// Generators, as an algebra, of the algebra A with basis BA (rows in
// row-major order, d x d matrices): the identity and random elements of A,
// until they generate an algebra of dimension dim A. Returns false if 20
// random elements do not suffice.
function AlgebraGenerators (F, d, BA)
   n := Nrows (BA);
   gens := [IdentityMatrix (F, d)];
   for k in [1..20] do
      x := Vector (F, [Random (F) : i in [1..n]]) * BA;
      Append (~gens, Matrix (F, d, d, Eltseq (x)));
      if Dimension (sub< MatrixAlgebra (F, d) | gens >) eq n then
         return true, gens;
      end if;
   end for;
   return false, _;
end function;

// is W invariant under every matrix in gens?
function IsInvariantUnder (W, gens)
   U := BasisMatrix (W);
   C := BasisMatrix (NullspaceOfTranspose (U));
   if Nrows (U) eq 0 or Nrows (C) eq 0 then return true; end if;
   Ct := Transpose (C);
   return forall{g : g in gens | IsZero (U * g * Ct)};
end function;

// Is the closure of the subspaces in spaces equal to the closure of G?
// Lat is the complete submodule lattice of M. Let A be the algebra of
// matrices preserving every element of spaces (tested against a few
// algebra generators of A where possible). If every join-irreducible
// submodule (one with exactly one maximal submodule) is A-invariant, then
// so is every submodule, as a sum of join-irreducible ones, so the
// stabiliser of spaces (the units of A) preserves every submodule.
// Otherwise -- which, over a very small field, does not prove failure, since
// the units need not span A -- the algebras for spaces and for all
// submodules are compared, and then the orders of the two stabilisers.
// Returns true or false, and a string saying which test was decisive.
function CompareWithLattice (M, spaces, Lat)
   V := VectorSpace (M);
   full := true;
   BA := ZeroMatrix (BaseRing (V), 0, Dimension (V)^2);
   changed := false;
   for W in OrderForCutting (spaces) do CutAlgebra (~full, ~BA, W, ~changed); end for;
   a := full select Dimension (V)^2 else Nrows (BA);
   JI := [Lat!i : i in [1..#Lat] | #MaximalSubmodules (Lat!i) eq 1];
   JIspaces := SubmodulesToSubspaces (M, [Module (e) : e in JI]);
   // test against generators of A if there are many join-irreducible
   // submodules (finding generators costs about as much as several tests
   // against a basis of A), otherwise against a basis
   ok := false;
   if not full and #JIspaces gt 50 then
      ok, gens := AlgebraGenerators (BaseRing (V), Dimension (V), BA);
   end if;
   if ok then
      invariant := forall{W : W in JIspaces | IsInvariantUnder (W, gens)};
   else
      invariant := forall{W : W in JIspaces | IsAInvariant (full, BA, W)};
   end if;
   if invariant then
      return true, Sprintf ("algebra (dimension %o) preserves the %o join-irreducible submodules",
                            a, #JI);
   end if;
   all := SubmodulesToSubspaces (M, [Module (Lat!i) : i in [1..#Lat]]);
   b := SpacesAlgebraDimension (all);
   if a eq b then
      return true, Sprintf ("algebras equal (dimension %o)", a);
   end if;
   oa := LMGOrder (StabiliserOfSpaces (spaces));
   ob := LMGOrder (StabiliserOfSpaces (all));
   if oa eq ob then
      return true, Sprintf ("algebras differ (%o, %o) but stabilisers have equal order %o",
                           a, b, oa);
   end if;
   return false, Sprintf ("stabiliser orders %o and %o", oa, ob);
end function;

// Is the sequence L (of submodules or of subspaces of M) dense in M?
// Checks that every element of L is G-invariant, and then compares with the
// complete submodule lattice (CompareWithLattice); fails if M has more than
// SubLimit submodules.
intrinsic VerifyDense (M :: ModGrp, L :: SeqEnum : SubLimit := 10^5)
   -> BoolElt, MonStgElt
{Is the sequence L of submodules or subspaces of M dense? Also return a string
saying which test was decisive. An error if M has more than SubLimit submodules}
   V := VectorSpace (M);
   if #L gt 0 and Type (L[1]) eq ModGrp then
      spaces := SubmodulesToSubspaces (M, L);
   else
      spaces := [sub< V | [V ! Eltseq (w) : w in Basis (W)] > : W in L];
   end if;
   gens := [ActionGenerator (M, i) : i in [1..Nagens (M)]];
   if exists{W : W in spaces | exists{g : g in gens |
            sub< V | [w * g : w in Basis (W)] > ne W}} then
      return false, "a space is not G-invariant";
   end if;
   Lat, complete := SubmoduleLattice (M : Limit := SubLimit);
   if not complete then
      error "more than", SubLimit, "submodules";
   end if;
   return CompareWithLattice (M, spaces, Lat);
end intrinsic;

// A probabilistic check for large modules, where VerifyDense cannot be used.
// Let A be the algebra of matrices preserving every element of L. If L is
// dense, then every submodule of M is A-invariant. We test this for Tries
// random submodules, each generated by one or two random elements of a
// random term of the radical series, against Elements random elements of A.
// A submodule that is not A-invariant is invariant under a random element
// of A with probability at most 1/q, so a failure is very unlikely to be
// missed; but success does not prove that L is dense.
intrinsic SpotCheckDense (M :: ModGrp, L :: SeqEnum : Tries := 200,
      Elements := 20) -> BoolElt, MonStgElt
{Check that Tries random submodules of M are invariant under the algebra of
matrices preserving every element of the sequence L of submodules or
subspaces of M. Also return a description of the result}
   V := VectorSpace (M);
   F := BaseRing (M);
   d := Dimension (M);
   if #L gt 0 and Type (L[1]) eq ModGrp then
      spaces := SubmodulesToSubspaces (M, L);
   else
      spaces := [sub< V | [V ! Eltseq (w) : w in Basis (W)] > : W in L];
   end if;
   gens := [ActionGenerator (M, i) : i in [1..Nagens (M)]];
   if exists{W : W in spaces | exists{g : g in gens |
            sub< V | [w * g : w in Basis (W)] > ne W}} then
      return false, "a space is not G-invariant";
   end if;

   // the algebra preserving every element of L
   full := true;
   BA := ZeroMatrix (F, 0, d^2);
   changed := false;
   for W in OrderForCutting (spaces) do
      CutAlgebra (~full, ~BA, W, ~changed);
   end for;
   n := full select d^2 else Nrows (BA);
   elts := [];
   for k in [1..Elements] do
      if full then
         x := Random (MatrixAlgebra (F, d));
      else
         x := Matrix (F, d, d, Eltseq (Vector (F, [Random (F) : i in [1..n]]) * BA));
      end if;
      Append (~elts, x);
   end for;

   R := JacobsonSeries (M);
   ell := #R - 1;
   for t in [1..Tries] do
      X := R[Random (1, ell)];
      B := Basis (X);
      vecs := [M ! &+[Random (F) * b : b in B] : j in [1..Random (1, 2)]];
      U := sub< M | vecs >;
      if not IsInvariantUnder (ModuleToSpace (M, U), elts) then
         return false, Sprintf ("a submodule of dimension %o is not invariant " cat
            "under the algebra (dimension %o)", Dimension (U), n);
      end if;
   end for;
   return true, Sprintf ("%o random submodules are invariant under %o random " cat
      "elements of the algebra (dimension %o)", Tries, Elements, n);
end intrinsic;
