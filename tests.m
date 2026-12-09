freeze;

// tests.m -- regression suite
//
//    results := RunAllTests (2);
//    results := RunAllTests (3 : LowerOrder := 48);
//
// Each test builds a module M, calls LoewyLength2 (M) (or DenseSubmodules,
// or the homogeneous case directly), and checks
//   (1) every returned space is G-invariant;
//   (2) the stabiliser of the returned spaces equals the stabiliser of
//       ALL submodules of M (the true closure): the algebra preserving the
//       returned spaces must preserve every join-irreducible submodule; if
//       not, the algebras and then the stabiliser orders are compared
//       (CompareWithLattice, loewy3.m).
// Check (2) is skipped, and the test reported as UNVERIFIED, if M has
// more than SubLimit submodules.
//
// Each test is run inside try/catch, so an error is recorded and the
// suite continues. A test whose example cannot be found in the search
// range is reported as SKIP.

import "basics.m": SubmodulesToSubspaces, MyChangeBasis;
import "identify-cases.m": IsHomJHomQCase_General;
import "HomJHomQgeneral.m": HomJHomQCase_General;
import "main.m": LoewyLength2;
import "loewy3.m": CompareWithLattice;
import "construct-examples.m": SplittingDegree,
   FindModulePairWithSplittingDegrees, FindTripleForFacs3,
   FindTripleForFacs3_Twisted, FindSelfExtTriple, FindGluedQuadruple,
   FindQuadrupleForT2, FindQuadrupleForT2_Twisted, BuildCoupledPiece,
   BuildDiagonalJoinTest3, BuildFacs3Test, BuildFullFacsTest, BuildT2Test,
   BuildT2FullTest, BuildGluedT2Test, LoewyLength2FromProjective,
   BuildNonHomogeneousFromProjectives;

// checks (1) and (2) above for a sequence of subspaces of M
function CheckSpaces (M, spaces : SubLimit := 20000)
   // (1) returned spaces are G-invariant
   V := VectorSpace (M);
   gens := [ActionGenerator (M, i) : i in [1..Nagens (M)]];
   for S in spaces do
      if exists{g : g in gens | sub< V | [v * g : v in Basis (S)] > ne S} then
         return "FAIL (a returned space is not G-invariant)";
      end if;
   end for;

   // (2) closure from returned spaces = closure from all submodules
   // (CompareWithLattice, loewy3.m)
   L, complete := SubmoduleLattice (M : Limit := SubLimit);
   if not complete then
      return Sprintf ("UNVERIFIED (more than %o submodules); #spaces = %o",
                      SubLimit, #spaces);
   end if;
   ok, how := CompareWithLattice (M, spaces, L);
   if ok then
      return Sprintf ("PASS (%o; #spaces %o, #submodules %o)", how, #spaces, #L);
   end if;
   return Sprintf ("FAIL (%o)", how);
end function;

function TestLL2 (name, M :
      SmallVarietyLimit := -1, LargeVarietyLimit := 100000,
      SubLimit := 20000, ExclusionRule := true)

   if Type (M) eq BoolElt then return "SKIP (no example found)"; end if;
   mods, spaces := LoewyLength2 (M :
      SmallVarietyLimit := SmallVarietyLimit,
      LargeVarietyLimit := LargeVarietyLimit, ExclusionRule := ExclusionRule);
   if Type (mods) eq BoolElt then
      return "FAIL (LoewyLength2 returned false)";
   end if;

   return CheckSpaces (M, spaces : SubLimit := SubLimit);
end function;

// Calls HomJHomQCase_General directly with StabilityCount := 1, so the
// completion step (points of V_G not in V_K) runs as soon as the order of
// K repeats once, typically while K is still larger than the closure.
// (StabilityCount := 0 runs it after the first sample, while K may still be
// very large, and Ext for such K can be prohibitively expensive.)
function TestCompletionStep (name, M : SubLimit := 20000, ExclusionRule := true)
   if Type (M) eq BoolElt then return "SKIP (no example found)"; end if;
   if not IsHomJHomQCase_General (M) then return "SKIP (not the homogeneous case)"; end if;
   // as in LoewyLength2: change basis, then call the homogeneous case;
   // samples of 2 points; completion step once the order of K repeats
   M2 := MyChangeBasis (M);
   spaces, mods := HomJHomQCase_General (M2 : SmallVarietyLimit := 1,
      StabilityCount := 1, FractionOfOriginal := 0.1, SolutionsLimit := 2,
      ExclusionRule := ExclusionRule);
   return CheckSpaces (M2, spaces : SubLimit := SubLimit);
end function;

// as TestLL2, but via DenseSubmodules (any Loewy length; loewy3.m)
function TestDense (name, M : SubLimit := 20000, InvariantTestLimit := 64,
      ExclusionRule := true, SmallVarietyLimit := -1)
   if Type (M) eq BoolElt then return "SKIP (no example found)"; end if;
   mods, spaces := DenseSubmodules (M : InvariantTestLimit := InvariantTestLimit,
      ExclusionRule := ExclusionRule, SmallVarietyLimit := SmallVarietyLimit);
   if #mods ne #spaces or
      exists{i : i in [1..#mods] | Dimension (mods[i]) ne Dimension (spaces[i])} then
      return "FAIL (mods and spaces do not correspond)";
   end if;
   return CheckSpaces (M, spaces : SubLimit := SubLimit);
end function;

// P / J^k(P)
function TopOfProjective (P, k)
   J := P;
   for i in [1..k] do J := JacobsonRadical (J); end for;
   return quo< P | J >;
end function;

intrinsic RunAllTests (p :: RngIntElt : LowerOrder := 2, OrderLimit := 200,
      SubLimit := 20000, IncludeAdaptive := true, IncludeProjectives := true,
      IncludeLoewy3 := true, ExclusionRule := true) -> SeqEnum
{Run the regression suite for DenseSubmodules over GF(p), on modules for
small groups of order in [LowerOrder..OrderLimit]; return the results.
ExclusionRule is passed on to DenseSubmodules and LoewyLength2}

   results := [];

   Run := procedure (name, builder, ~results : SVL := -1)
      try
         M := builder ();
         status := TestLL2 (name, M : SmallVarietyLimit := SVL,
                            SubLimit := SubLimit, ExclusionRule := ExclusionRule);
      catch err
         status := "ERROR: " cat Sprint (err`Object);
      end try;
      "RESULT:", name, "--", status;
      Append (~results, <name, status>);
   end procedure;

   RunC := procedure (name, builder, ~results)
      try
         M := builder ();
         status := TestCompletionStep (name, M : SubLimit := SubLimit,
                            ExclusionRule := ExclusionRule);
      catch err
         status := "ERROR: " cat Sprint (err`Object);
      end try;
      "RESULT:", name, "--", status;
      Append (~results, <name, status>);
   end procedure;

   // BuildCoupledPiece (A, B, m, n) needs n <= m * dim_{End(B)} Ext(A, B);
   // cap n accordingly
   Coupled := function (A, B, m, n)
      d := Dimension (Ext (A, B)) div SplittingDegree (B);
      return BuildCoupledPiece (A, B, m, Minimum (n, m * d));
   end function;

   RunD := procedure (name, builder, ~results : InvariantTestLimit := 64)
      try
         M := builder ();
         status := TestDense (name, M : SubLimit := SubLimit,
                              InvariantTestLimit := InvariantTestLimit,
                              ExclusionRule := ExclusionRule);
      catch err
         status := "ERROR: " cat Sprint (err`Object);
      end try;
      "RESULT:", name, "--", status;
      Append (~results, <name, status>);
   end procedure;

   // ---------------- module pairs used by several tests ----------------

   Pair := function (e, f)
      G, A, B := FindModulePairWithSplittingDegrees (p, e, f :
                    LowerOrder := LowerOrder, OrderLimit := OrderLimit);
      if Type (G) eq BoolElt then return false, _, _; end if;
      return G, A, B;
   end function;

   SelfExt := function ()
      G, B, A2 := FindSelfExtTriple (p : LowerOrder := LowerOrder,
                                     OrderLimit := OrderLimit);
      if Type (G) eq BoolElt then return false, _, _; end if;
      return G, B, A2;
   end function;

   // ---------------- 1. semisimple ----------------

   Run ("semisimple (incl. non-abs. irreducible)", function ()
      G, A, B := Pair (2, 1);
      if Type (G) eq BoolElt then G, A, B := Pair (1, 1); end if;
      if Type (G) eq BoolElt then return false; end if;
      return DirectSum ([A, A, A, B, B]);
   end function, ~results);

   // ---------------- 2. Q irreducible ----------------

   // P/J^2(P) for a projective indecomposable P has irreducible top; take
   // the one with the largest radical. (BuildCoupledPiece (A, B, 1, n)
   // needs dim Ext(A, B) >= n, which often fails.)
   Run ("Q irreducible (P/J^2(P) with largest radical)", function ()
      G, A, B := Pair (1, 1);
      if Type (G) eq BoolElt then return false; end if;
      IP := ProjectiveIndecomposables (G, GF (p));
      Ls := [LoewyLength2FromProjective (P) : P in IP];
      Ls := [L : L in Ls | Dimension (JacobsonRadical (L)) gt 0];
      if #Ls eq 0 then return false; end if;
      _, i := Maximum ([Dimension (JacobsonRadical (L)) : L in Ls]);
      return Ls[i];
   end function, ~results);

   Run ("Q irreducible, radical B^n with n = min(2, dim Ext(A,B))", function ()
      G, A, B := Pair (1, 1);
      if Type (G) eq BoolElt then return false; end if;
      n := Minimum (2, Dimension (Ext (A, B)));
      return BuildCoupledPiece (A, B, 1, n);
   end function, ~results);

   // ---------------- 3. J irreducible, Q homogeneous ----------------

   Run ("J irreducible, Q homogeneous, A not iso B, abs. irred., extra A", function ()
      G, A, B := Pair (1, 1);
      if Type (G) eq BoolElt then return false; end if;
      return DirectSum ([BuildCoupledPiece (A, B, 2, 1), A]);
   end function, ~results);

   Run ("J irreducible, Q homogeneous, A not iso B, A non-abs. irred.", function ()
      G, A, B := Pair (2, 1);
      if Type (G) eq BoolElt then return false; end if;
      return DirectSum ([BuildCoupledPiece (A, B, 2, 1), A]);
   end function, ~results);

   Run ("J irreducible, Q homogeneous, A iso B", function ()
      G, B, A2 := SelfExt ();
      if Type (G) eq BoolElt then return false; end if;
      return BuildCoupledPiece (B, B, 2, 1);
   end function, ~results);

   // ---------------- 4. J and Q homogeneous, m, n > 1 ----------------

   for ef in [<1, 1>, <2, 1>, <1, 2>, <2, 2>] do
      Run (Sprintf ("J, Q homogeneous, splitting degrees %o, %o", ef[1], ef[2]),
         function ()
            G, A, B := Pair (ef[1], ef[2]);
            if Type (G) eq BoolElt then return false; end if;
            return BuildCoupledPiece (A, B, 2, 2);
         end function, ~results);
   end for;

   Run ("J, Q homogeneous, with semisimple summand outside J", function ()
      G, A, B := Pair (1, 1);
      if Type (G) eq BoolElt then return false; end if;
      return DirectSum ([BuildCoupledPiece (A, B, 2, 2), A]);
   end function, ~results);

   Run ("J, Q homogeneous, A iso B", function ()
      G, B, A2 := SelfExt ();
      if Type (G) eq BoolElt then return false; end if;
      return BuildCoupledPiece (B, B, 2, 2);
   end function, ~results);

   if IncludeAdaptive then
      // SmallVarietyLimit := 1 forces sampling and the completion step
      Run ("adaptive path, J, Q homogeneous", function ()
         G, A, B := Pair (1, 1);
         if Type (G) eq BoolElt then return false; end if;
         return BuildCoupledPiece (A, B, 2, 2);
      end function, ~results : SVL := 1);
      Run ("adaptive path, A iso B", function ()
         G, B, A2 := SelfExt ();
         if Type (G) eq BoolElt then return false; end if;
         return BuildCoupledPiece (B, B, 2, 2);
      end function, ~results : SVL := 1);
      Run ("adaptive path, splitting degrees 2, 2", function ()
         G, A, B := Pair (2, 2);
         if Type (G) eq BoolElt then return false; end if;
         return BuildCoupledPiece (A, B, 2, 2);
      end function, ~results : SVL := 1);
      Run ("adaptive path, larger: J, Q homogeneous, 3 x 3", function ()
         G, A, B := Pair (1, 1);
         if Type (G) eq BoolElt then return false; end if;
         return BuildCoupledPiece (A, B, 3, 3);
      end function, ~results : SVL := 1);
      Run ("adaptive path, larger: t=1 general case, multiplicities 2", function ()
         G, A1, A2, B := FindTripleForFacs3 (p : LowerOrder := LowerOrder,
                                             OrderLimit := OrderLimit);
         if Type (G) eq BoolElt then return false; end if;
         return BuildFacs3Test (A1, B, A2, 2, 2, 2, 2);
      end function, ~results : SVL := 1);
   end if;

   // ---------- completion step (V_G minus V_K), called directly ----------

   RunC ("completion step: J, Q homogeneous, 3 x 3", function ()
      G, A, B := Pair (1, 1);
      if Type (G) eq BoolElt then return false; end if;
      return BuildCoupledPiece (A, B, 3, 3);
   end function, ~results);

   RunC ("completion step: A iso B, 2 x 3", function ()
      G, B, A2 := SelfExt ();
      if Type (G) eq BoolElt then return false; end if;
      return Coupled (B, B, 2, 3);
   end function, ~results);

   RunC ("completion step: splitting degrees 2, 2, 2 x 3", function ()
      G, A, B := Pair (2, 2);
      if Type (G) eq BoolElt then return false; end if;
      return Coupled (A, B, 2, 3);
   end function, ~results);

   // a subgroup H < G acting with the same submodule lattice: H is not
   // closed, so K = H never holds and the stability trigger must fire
   NonClosed := function (M)
      L := SubmoduleLattice (M);
      for X in MaximalSubgroups (Group (M)) do
         MH := Restriction (M, X`subgroup);
         LH, complete := SubmoduleLattice (MH : Limit := #L + 1);
         if complete and #LH eq #L then return MH; end if;
      end for;
      return false;
   end function;

   Run ("adaptive path, non-closed group (restriction to a subgroup)", function ()
      G, A, B := Pair (1, 1);
      if Type (G) eq BoolElt then return false; end if;
      return NonClosed (BuildCoupledPiece (A, B, 3, 3));
   end function, ~results : SVL := 1);

   RunC ("completion step: non-closed group (restriction to a subgroup)", function ()
      G, A, B := Pair (1, 1);
      if Type (G) eq BoolElt then return false; end if;
      return NonClosed (BuildCoupledPiece (A, B, 3, 3));
   end function, ~results);

   // ---------------- 5. general case, t = 1 (DenseT1Case) ----------------

   Run ("t=1, Facs_i1 and Facs_i2 (diagonal joins)", function ()
      G, A, B := Pair (2, 1);
      if Type (G) eq BoolElt then G, A, B := Pair (1, 1); end if;
      if Type (G) eq BoolElt then return false; end if;
      return BuildDiagonalJoinTest3 (A, B, 2, 2, 1, 1);
   end function, ~results);

   Run ("t=1, Facs_i1 and Facs_i3 (two components sharing B)", function ()
      G, A1, A2, B := FindTripleForFacs3 (p : LowerOrder := LowerOrder,
                                          OrderLimit := OrderLimit);
      if Type (G) eq BoolElt then return false; end if;
      return BuildFacs3Test (A1, B, A2, 1, 1, 1, 1);
   end function, ~results);

   Run ("t=1, Facs_i1, Facs_i2, Facs_i3 all nonzero", function ()
      G, A1, A2, B := FindTripleForFacs3 (p : LowerOrder := LowerOrder,
                                          OrderLimit := OrderLimit);
      if Type (G) eq BoolElt then return false; end if;
      return BuildFullFacsTest (A1, B, A2, 1, 1, 1, 1, 1, 1);
   end function, ~results);

   Run ("t=1, all Facs nonzero, twisted (splitting degree 2)", function ()
      G, A1, A2, B := FindTripleForFacs3_Twisted (p, 2 :
                         LowerOrder := LowerOrder, OrderLimit := OrderLimit);
      if Type (G) eq BoolElt then return false; end if;
      return BuildFullFacsTest (A1, B, A2, 1, 1, 1, 1, 1, 1);
   end function, ~results);

   Run ("t=1, component of Q of the same type as J (regression)", function ()
      G, B, A2 := SelfExt ();
      if Type (G) eq BoolElt then return false; end if;
      return BuildFacs3Test (B, B, A2, 1, 1, 1, 1);
   end function, ~results);

   // ---------------- 6. general case, t > 1 (GeneralHom) ----------------

   Run ("t=2, s=1", function ()
      G, A1, B1, A2, B2 := FindQuadrupleForT2 (p : LowerOrder := LowerOrder,
                              OrderLimit := OrderLimit, RequireA1A2Isomorphic := true);
      if Type (G) eq BoolElt then return false; end if;
      return BuildT2Test (A1, B1, A2, B2, 1, 1, 1, 1);
   end function, ~results);

   Run ("t=2, s=2", function ()
      G, A1, B1, A2, B2 := FindQuadrupleForT2 (p : LowerOrder := LowerOrder,
                              OrderLimit := OrderLimit, RequireA1A2Isomorphic := false);
      if Type (G) eq BoolElt then return false; end if;
      return BuildT2Test (A1, B1, A2, B2, 1, 1, 1, 1);
   end function, ~results);

   Run ("t=2, twisted, with extra split-off copies", function ()
      G, A1, B1, A2, B2 := FindQuadrupleForT2_Twisted (p, 2 :
                              LowerOrder := LowerOrder, OrderLimit := OrderLimit,
                              RequireA1A2Isomorphic := false);
      if Type (G) eq BoolElt then return false; end if;
      return BuildT2FullTest (A1, B1, A2, B2, 1, 1, 1, 1, 1, 1);
   end function, ~results);

   Run ("t=2, glued: M/B2 and M/B1 have irreducible socles (regression)", function ()
      G, A, A2, B1, B2 := FindGluedQuadruple (p : LowerOrder := LowerOrder,
                              OrderLimit := OrderLimit);
      if Type (G) eq BoolElt then return false; end if;
      return BuildGluedT2Test (A, A2, B1, B2);
   end function, ~results);

   // ---------------- 7. from projective indecomposables ----------------

   if IncludeProjectives then
      Run ("sum of P_i/J^2(P_i), one of each", function ()
         G, A, B := Pair (1, 1);
         if Type (G) eq BoolElt then return false; end if;
         IP := ProjectiveIndecomposables (G, GF (p));
         return BuildNonHomogeneousFromProjectives (G, GF (p),
                   [<i, 1> : i in [1..#IP]]);
      end function, ~results);
   end if;

   // ---------------- 8. Loewy length 3 (DenseSubmodules) ----------------

   if IncludeLoewy3 then
      // P / J^3(P) of Loewy length exactly 3, with the largest radical
      L3 := function (k)
         G, A, B := Pair (1, 1);
         if Type (G) eq BoolElt then return false; end if;
         IP := ProjectiveIndecomposables (G, GF (p));
         Ls := [TopOfProjective (P, k) : P in IP];
         Ls := [L : L in Ls | LoewyLength (L) eq k];
         if #Ls eq 0 then return false; end if;
         _, i := Maximum ([Dimension (L) : L in Ls]);
         return Ls[i];
      end function;

      RunD ("Loewy length 3: P/J^3(P), largest", function ()
         return L3 (3);
      end function, ~results);

      RunD ("Loewy length 3: sum of the P_i/J^3(P_i)", function ()
         G, A, B := Pair (1, 1);
         if Type (G) eq BoolElt then return false; end if;
         IP := ProjectiveIndecomposables (G, GF (p));
         Ls := [TopOfProjective (P, 3) : P in IP];
         if Maximum ([LoewyLength (L) : L in Ls]) lt 3 then return false; end if;
         return DirectSum (Ls);
      end function, ~results);

      RunD ("Loewy length 3: P/J^3(P) plus a copy of its top", function ()
         M := L3 (3);
         if Type (M) eq BoolElt then return false; end if;
         T := quo< M | JacobsonRadical (M) >;
         return DirectSum ([M, T]);
      end function, ~results);

      RunD ("Loewy length 3: P/J^3(P) plus a copy of its top, no invariance test", function ()
         M := L3 (3);
         if Type (M) eq BoolElt then return false; end if;
         T := quo< M | JacobsonRadical (M) >;
         return DirectSum ([M, T]);
      end function, ~results : InvariantTestLimit := 0);

      RunD ("Loewy length 4: P/J^4(P), largest", function ()
         return L3 (4);
      end function, ~results);

      RunD ("Loewy length <= 2 via DenseSubmodules", function ()
         G, A, B := Pair (1, 1);
         if Type (G) eq BoolElt then return false; end if;
         return BuildCoupledPiece (A, B, 2, 2);
      end function, ~results);
   end if;

   // ---------------- regression: change of basis, V/J(V) irreducible ----------------
   // PSL(2,9) over GF(3): P/J^2(P) for the PIM of the 6-dimensional simple
   // module has V/J(V) irreducible and J(V) = 4 + 4. The result depended on
   // the random decomposition of J(V), so DenseSubmodules is run 5 times.
   if p eq 3 then
      name := "V/J(V) irreducible, J(V) = 4+4 (PSL(2,9), P/J^2(P)), 5 runs (regression)";
      try
         G := PSL (2, 9);
         I := [x : x in IrreducibleModules (G, GF (3)) | Dimension (x) eq 6];
         M := TopOfProjective (ProjectiveIndecomposableModule (I[1]), 2);
         status := "";
         for k in [1..5] do
            status := TestDense (name, M : SubLimit := SubLimit,
                         ExclusionRule := ExclusionRule);
            if Substring (status, 1, 4) ne "PASS" then break; end if;
         end for;
      catch err
         status := "ERROR: " cat Sprint (err`Object);
      end try;
      "RESULT:", name, "--", status;
      Append (~results, <name, status>);
   end if;

   // ---------------- regression: n = 1, B not absolutely irreducible ----------------
   // Alt(4) over GF(2): A trivial, B 2-dimensional with End(B) = GF(4). V has
   // V/J(V) = A^7, J(V) = B (glue two copies of P/J^2(P) for A along their
   // socles by a non-scalar endomorphism of B, then add A^5). With
   // SmallVarietyLimit := 0 the completion step builds the K-side equations,
   // where End(B) need not act (paper, Lemma 2.8); 5 runs.
   if p eq 2 then
      name := "J(V) = B irreducible, not abs. irred., A not iso B, n = 1 (regression)";
      try
         G := Alt (4);
         F := GF (2);
         A := TrivialModule (G, F);
         P := ProjectiveIndecomposableModule (A);
         X := quo< P | JacobsonRadical (JacobsonRadical (P)) >;
         JX := JacobsonRadical (X);
         hs := [Matrix (h) : h in AHom (JX, JX) | not IsZero (Matrix (h)) and
                                                 Matrix (h) ne IdentityMatrix (F, 2)];
         Y := DirectSum (X, X);
         gensD := [Y ! (Eltseq (X ! b) cat
                        Eltseq (X ! (JX ! Eltseq (Vector (F, Eltseq (b)) * hs[1])))) :
                   b in Basis (JX)];
         V := quo< Y | sub< Y | gensD > >;
         M := DirectSum ([V] cat [A : i in [1..2]]);
         status := "";
         for k in [1..5] do
            status := TestDense (name, M : SubLimit := SubLimit,
                         ExclusionRule := ExclusionRule, SmallVarietyLimit := 0);
            if Substring (status, 1, 4) ne "PASS" then break; end if;
         end for;
      catch err
         status := "ERROR: " cat Sprint (err`Object);
      end try;
      "RESULT:", name, "--", status;
      Append (~results, <name, status>);
   end if;

   // ---------------- summary ----------------

   "\n==================== SUMMARY (p =", p, ") ====================";
   for r in results do
      printf "%o : %o\n", r[1], r[2];
   end for;
   npass := #[r : r in results | Substring (r[2], 1, 4) eq "PASS"];
   nfail := #[r : r in results | Substring (r[2], 1, 4) in {"FAIL", "ERRO"}];
   "passed:", npass, " failed or error:", nfail, " other:",
      #results - npass - nfail;

   return results;
end intrinsic;
