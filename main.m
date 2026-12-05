freeze;

// main.m -- dense sets of submodules of modules of Loewy length at most 2
// (paper, Sec 3). LoewyLength2 is called by DenseSubmodules (loewy3.m),
// the main entry point.
//
// Options:
// LargeVarietyLimit -- maximum # of solutions to process from variety
// SmallVarietyLimit -- process the complete variety if #V is at most this;
//    -1 (default): automatic, 3 * (StabilityCount + 1) * SolutionsLimit
//    (= 450 with the defaults) -- see HomJHomQCase_General
// MaxBasicOrbit -- can we apply FPGroupStrong? (homogeneous case only)
// ComputeStab -- false in recursive calls (see the return values below)

import "basics.m": SubmodulesToSubspaces, MyHomogeneousComponents,
   MyChangeBasis;
import "identify-cases.m": IsIrreducibleQCase, IsHomJHomQCase_General,
   IsGeneralCase;
import "semisimple.m": SemisimpleCase;
import "HomJHomQgeneral.m": HomJHomQCase_General;

forward LoewyLength2;

// the submodule U of a submodule of M, as a submodule of M
function AsSubmoduleOf (M, U)
   return sub< M | [M ! b : b in Basis (U)] >;
end function;

// =====================================================================
// General case of Loewy length 2 (paper, Sec 3.4): V/J(V) or J(V) is not
// homogeneous.
//   DenseT1Case -- J(V) homogeneous (Sec 3.4.1, Proposition 3.11)
//   GeneralHom  -- J(V) not homogeneous (Sec 3.4.2, Lemma 3.12); reduces
//                  to DenseT1Case on the quotients V / M_j
// =====================================================================

// J(V) homogeneous (paper, Sec 3.4.1).
// For each homogeneous component H_i of Q = V/J, with inverse image W_i:
//   if H_i has the same type as J: a dense set of W_i;
//   otherwise: a dense set of T_i, the sum of the reducible indecomposable
//   direct summands of W_i.
// Together with a dense set of Soc(V), and the inverse images of a dense
// set of V/J(V), this is dense in V (Proposition 3.11).
function DenseT1Case (M1 : SmallVarietyLimit := -1, LargeVarietyLimit := 100000,
      ExclusionRule := true)

   J := JacobsonRadical (M1);
   Q, proj := quo< M1 | J >;
   HQ := MyHomogeneousComponents (Q);
   BJ := IndecomposableSummands (J)[1];      // type of J

   DenseOf := function (U)
      _, mods := LoewyLength2 (U : ComputeStab := false,
         SmallVarietyLimit := SmallVarietyLimit,
         LargeVarietyLimit := LargeVarietyLimit, ExclusionRule := ExclusionRule);
      return [AsSubmoduleOf (M1, X) : X in mods];
   end function;

   Sall := [];
   for i in [1..#HQ] do
      Wi := (&+HQ[i]) @@ proj;
      if IsIsomorphic (HQ[i][1], BJ) then
         vprintf Dense, 2: "Component %o of V/J(V) has the same type as J(V)\n", i;
         Sall cat:= DenseOf (Wi);
      else
         R := [X : X in IndecomposableSummands (Wi) | not IsIrreducible (X)];
         vprintf Dense, 2: "Component %o of V/J(V): %o reducible indecomposable summands\n", i, #R;
         if #R gt 0 then
            Sall cat:= DenseOf (&+R);
         end if;
      end if;
   end for;

   // dense set of Soc(V)
   Sall cat:= DenseOf (Socle (M1));

   // inverse images of a dense set of V/J(V)
   _, modsQ := LoewyLength2 (Q : ComputeStab := false,
      SmallVarietyLimit := SmallVarietyLimit,
      LargeVarietyLimit := LargeVarietyLimit, ExclusionRule := ExclusionRule);
   Sall cat:= [AsSubmoduleOf (M1, X @@ proj) : X in modsQ];

   Sall := SetToSequence (Set (Sall));
   spaces := SubmodulesToSubspaces (M1, Sall);
   return spaces, Sall;
end function;

// J(V) has t homogeneous components (paper, Sec 3.4.2)
function GeneralHom (M : SmallVarietyLimit := -1, LargeVarietyLimit := 100000,
      ExclusionRule := true)

   J := JacobsonRadical (M);
   HJ := MyHomogeneousComponents (J);
   t := #HJ;
   vprintf Dense, 2: "General case: J(V) has %o homogeneous components\n", t;

   if t eq 1 then
      return DenseT1Case (M : SmallVarietyLimit := SmallVarietyLimit,
          LargeVarietyLimit := LargeVarietyLimit, ExclusionRule := ExclusionRule);
   end if;

   // A dense set of submodules of J is needed explicitly: the lifted
   // sets below all contain the relevant M_j, and need not cut out M_j
   // (or L_j) themselves -- e.g. if every nonzero submodule of each V_j
   // contains J(V_j), every lifted module contains J. Adding a dense set
   // of J makes every G-submodule of J, in particular each L_j and M_j,
   // K-invariant.
   inj := Morphism (J, M);
   _, EJ := SemisimpleCase (J);
   L := [inj (e): e in EJ];
   for j in [1..t] do
      Mj := &+[&+HJ[k] : k in [1..t] | k ne j];
      Vj, projj := quo < M | Mj >;
      spaces_j, mods_j := DenseT1Case (Vj : SmallVarietyLimit := SmallVarietyLimit,
          LargeVarietyLimit := LargeVarietyLimit, ExclusionRule := ExclusionRule);
      lifted := [m @@ projj : m in mods_j];
      L cat:= lifted;
   end for;

   L := SetToSequence (Set (L));
   spaces := SubmodulesToSubspaces (M, L);
   return spaces, L;
end function;

// =====================================================================
// Loewy length at most 2
// =====================================================================

// U submodule of V
// CB change of basis from V to W
// return U as submodule of W
function ChangeBasisModule (U, V, W, CB)
   BM := Matrix ([Eltseq (V!U.i): i in [1..Dimension (U)]]);
   ImBM := BM * CB; // image basis, expressed in W's ambient coordinates
   UW := sub<W | Rows(ImBM)>;
   return UW;
end function;

// Returns mods, spaces, _ at top level, and spaces, mods, CB if
// ComputeStab is false.
function LoewyLength2 (N: SmallVarietyLimit := -1, LargeVarietyLimit := 100000,
   MaxBasicOrbit := 10^6, ComputeStab := true, ExclusionRule := true)

   M, CB := MyChangeBasis (N);
   // (a BSGS and presentation of the action group are needed only for Ext,
   // in the homogeneous case, which constructs them: PrepareModule)

   l := LoewyLength (M);
   if l gt 2 then error "LoewyLength2: module has Loewy length", l; end if;

   if IsSemisimple (M) then
      vprintf Dense, 1: "Loewy length %o, dimension %o: semisimple\n", l, Dimension (M);
      spaces, mods := SemisimpleCase (M);
      mods := [ChangeBasisModule (u, M, N, CB^+1): u in mods];
      spaces := SubmodulesToSubspaces (N, mods);
      if ComputeStab eq false then
         return spaces, mods, CB;
      end if;
   elif IsIrreducibleQCase (M) then
      vprintf Dense, 1: "Loewy length %o, dimension %o: V/J(V) irreducible\n", l, Dimension (M);
      J := JacobsonRadical (M);
      // the recursive call returns submodules of J in J's own coordinates
      // (its change of basis has already been undone), so only CB is needed
      spaces, mods := $$(J: ComputeStab := false);
      mods := [M] cat [sub< M | [M!u: u in Basis (A)]>: A in mods];
      mods := [ChangeBasisModule (u, M, N, CB^+1): u in mods];
      spaces := SubmodulesToSubspaces (N, mods);
      if ComputeStab eq false then
         return spaces, mods, CB;
      end if;
   elif IsHomJHomQCase_General (M) then
      vprintf Dense, 1: "Loewy length %o, dimension %o: J(V) and V/J(V) homogeneous\n", l, Dimension (M);
      spaces, mods := HomJHomQCase_General (M: MaxBasicOrbit := MaxBasicOrbit,
         SmallVarietyLimit := SmallVarietyLimit,
         LargeVarietyLimit := LargeVarietyLimit, ExclusionRule := ExclusionRule);
      mods := [ChangeBasisModule (u, M, N, CB^+1): u in mods];
      spaces := SubmodulesToSubspaces (N, mods);
      if ComputeStab eq false then
         return spaces, mods, CB;
      end if;
   else
      assert IsGeneralCase (M);
      vprintf Dense, 1: "Loewy length %o, dimension %o: general case\n", l, Dimension (M);
      spaces, mods := GeneralHom (M: SmallVarietyLimit := SmallVarietyLimit,
         LargeVarietyLimit := LargeVarietyLimit, ExclusionRule := ExclusionRule);
      mods := [ChangeBasisModule (u, M, N, CB^+1): u in mods];
      spaces := SubmodulesToSubspaces (N, mods);
      if ComputeStab eq false then
         return spaces, mods, CB;
      end if;
   end if;

   return mods, spaces, _;
end function;
