freeze;

// construct-examples.m -- modules for the test suite (tests.m)

import "modextfns.m": ModuleExtension;

// =====================================================================
// Every function below takes a LowerOrder parameter (default 2) as
// well as OrderLimit, and searches SmallGroup orders in
// [LowerOrder..OrderLimit]. Passing a larger LowerOrder skips past
// whatever group the search would otherwise find first, letting you
// explore different (typically larger) examples rather than always
// landing on the same minimal one.
// =====================================================================

function SplittingDegree (A)
   flag, C, deg := IsAbsolutelyIrreducible (A);
   if flag then return 1; end if;
   return deg;
end function;

function FindModulePairWithSplittingDegrees (p, e_target, f_target
                                                  : LowerOrder := 2,
                                                    OrderLimit := 200,
                                                    RequireNonIsomorphic := true)
   for ord in [LowerOrder..OrderLimit] do
      nG := NumberOfSmallGroups (ord);
      for gid in [1..nG] do
         G := SmallGroup (ord, gid);
         if IsAbelian (G) then continue; end if;
         mods := IrreducibleModules (G, GF (p));

         Amods := [A : A in mods | SplittingDegree (A) eq e_target];
         Bmods := [B : B in mods | SplittingDegree (B) eq f_target];
         if #Amods eq 0 or #Bmods eq 0 then continue; end if;

         for A in Amods do
            for B in Bmods do
               if RequireNonIsomorphic and IsIsomorphic (A, B) then continue; end if;
               if Dimension (Ext (A, B)) gt 0 then
                  return G, A, B;
               end if;
            end for;
         end for;
      end for;
   end for;
   return false, _, _;
end function;

function FindTripleForFacs3 (p : LowerOrder := 2, OrderLimit := 200)
   for ord in [LowerOrder..OrderLimit] do
      nG := NumberOfSmallGroups (ord);
      for gid in [1..nG] do
         G := SmallGroup (ord, gid);
         if IsAbelian (G) then continue; end if;
         mods := IrreducibleModules (G, GF (p));
         for B in mods do
            partners := [X : X in mods | not IsIsomorphic (X, B)
                                          and Dimension (Ext (X, B)) gt 0];
            if #partners ge 2 then
               for i in [1..#partners] do
                  for j in [i+1..#partners] do
                     if not IsIsomorphic (partners[i], partners[j]) then
                        return G, partners[i], partners[j], B;
                     end if;
                  end for;
               end for;
            end if;
         end for;
      end for;
   end for;
   return false, _, _, _;
end function;

function FindTripleForFacs3_Twisted (p, e_target
                                          : LowerOrder := 2, OrderLimit := 200)
   for ord in [LowerOrder..OrderLimit] do
      nG := NumberOfSmallGroups (ord);
      for gid in [1..nG] do
         G := SmallGroup (ord, gid);
         if IsAbelian (G) then continue; end if;
         mods := IrreducibleModules (G, GF (p));
         for B in mods do
            partners := [X : X in mods | not IsIsomorphic (X, B)
                                          and SplittingDegree (X) eq e_target
                                          and Dimension (Ext (X, B)) gt 0];
            if #partners ge 2 then
               for i in [1..#partners] do
                  for j in [i+1..#partners] do
                     if not IsIsomorphic (partners[i], partners[j]) then
                        return G, partners[i], partners[j], B;
                     end if;
                  end for;
               end for;
            end if;
         end for;
      end for;
   end for;
   return false, _, _, _;
end function;

// B with Ext(B,B) <> 0, and A2 not isomorphic to B with Ext(A2,B) <> 0:
// BuildFacs3Test (B, B, A2, 1, 1, 1, 1) then has a component of Q of the
// same type as J (paper Sec 3.5.1, case A_i = B).

function FindSelfExtTriple (p : LowerOrder := 2, OrderLimit := 200)
   for ord in [LowerOrder..OrderLimit] do
      for gid in [1..NumberOfSmallGroups (ord)] do
         G := SmallGroup (ord, gid);
         if IsAbelian (G) then continue; end if;
         mods := IrreducibleModules (G, GF (p));
         for B in mods do
            if Dimension (Ext (B, B)) eq 0 then continue; end if;
            for A2 in mods do
               if not IsIsomorphic (A2, B) and Dimension (Ext (A2, B)) gt 0 then
                  return G, B, A2;
               end if;
            end for;
         end for;
      end for;
   end for;
   return false, _, _;
end function;

// A not iso A2, B1 not iso B2, and all four of Ext(A,B1), Ext(A,B2),
// Ext(A2,B1), Ext(A2,B2) nonzero: input for BuildGluedT2Test (paper
// Sec 3.5.2, the example showing T_0 is needed).

function FindGluedQuadruple (p : LowerOrder := 2, OrderLimit := 200)
   for ord in [LowerOrder..OrderLimit] do
      for gid in [1..NumberOfSmallGroups (ord)] do
         G := SmallGroup (ord, gid);
         if IsAbelian (G) then continue; end if;
         mods := IrreducibleModules (G, GF (p));
         for A in mods do
            for A2 in mods do
               if IsIsomorphic (A, A2) then continue; end if;
               for B1 in mods do
                  if Dimension (Ext (A, B1)) eq 0 or
                     Dimension (Ext (A2, B1)) eq 0 then continue; end if;
                  for B2 in mods do
                     if IsIsomorphic (B1, B2) then continue; end if;
                     if Dimension (Ext (A, B2)) gt 0 and
                        Dimension (Ext (A2, B2)) gt 0 then
                        return G, A, A2, B1, B2;
                     end if;
                  end for;
               end for;
            end for;
         end for;
      end for;
   end for;
   return false, _, _, _, _;
end function;

function FindQuadrupleForT2 (p : LowerOrder := 2, OrderLimit := 200,
                                  RequireA1A2Isomorphic := false)
   for ord in [LowerOrder..OrderLimit] do
      nG := NumberOfSmallGroups (ord);
      for gid in [1..nG] do
         G := SmallGroup (ord, gid);
         if IsAbelian (G) then continue; end if;
         mods := IrreducibleModules (G, GF (p));

         pairs := [];
         for A in mods do
            for B in mods do
               if Dimension (Ext (A, B)) gt 0 then
                  Append (~pairs, <A, B>);
               end if;
            end for;
         end for;
         if #pairs lt 2 then continue; end if;

         for i in [1..#pairs] do
            for j in [1..#pairs] do
               if i eq j then continue; end if;
               A1 := pairs[i][1]; B1 := pairs[i][2];
               A2 := pairs[j][1]; B2 := pairs[j][2];
               if IsIsomorphic (B1, B2) then continue; end if;
               if RequireA1A2Isomorphic and not IsIsomorphic (A1, A2) then continue; end if;
               if not RequireA1A2Isomorphic and IsIsomorphic (A1, A2) then continue; end if;
               return G, A1, B1, A2, B2;
            end for;
         end for;
      end for;
   end for;
   return false, _, _, _, _;
end function;

function FindQuadrupleForT2_Twisted (p, e_target
                                          : LowerOrder := 2, OrderLimit := 200,
                                            RequireA1A2Isomorphic := false)
   for ord in [LowerOrder..OrderLimit] do
      nG := NumberOfSmallGroups (ord);
      for gid in [1..nG] do
         G := SmallGroup (ord, gid);
         if IsAbelian (G) then continue; end if;
         mods := IrreducibleModules (G, GF (p));

         pairs := [];
         for A in mods do
            if SplittingDegree (A) ne e_target then continue; end if;
            for B in mods do
               if Dimension (Ext (A, B)) gt 0 then
                  Append (~pairs, <A, B>);
               end if;
            end for;
         end for;
         if #pairs lt 2 then continue; end if;

         for i in [1..#pairs] do
            for j in [1..#pairs] do
               if i eq j then continue; end if;
               A1 := pairs[i][1]; B1 := pairs[i][2];
               A2 := pairs[j][1]; B2 := pairs[j][2];
               if IsIsomorphic (B1, B2) then continue; end if;
               if RequireA1A2Isomorphic and not IsIsomorphic (A1, A2) then continue; end if;
               if not RequireA1A2Isomorphic and IsIsomorphic (A1, A2) then continue; end if;
               return G, A1, B1, A2, B2;
            end for;
         end for;
      end for;
   end for;
   return false, _, _, _, _;
end function;

// =====================================================================
// Construction of test modules
// =====================================================================

function BuildCoupledPiece (Ac, Bc, mc, nc : Tries := 200)
   Qc := DirectSum ([Ac : i in [1..mc]]);
   Jc := DirectSum ([Bc : i in [1..nc]]);
   ext, rho := Ext (Qc, Jc);
   if Dimension (ext) eq 0 then
      error "Ext = 0 for this (Ac,Bc,mc,nc)";
   end if;
   for attempt in [1..Tries] do
      repeat
         e := Random (ext);
      until e ne 0;
      M_try := ModuleExtension (Qc, Jc, e, rho);
      if LoewyLength (M_try) eq 2 and Dimension (JacobsonRadical (M_try)) eq Dimension (Jc) then
         return M_try;
      end if;
   end for;
   error "failed to build a non-degenerate coupled piece in", Tries, "attempts";
end function;

// t=1 constructions

function BuildDiagonalJoinTest3 (A, B, m_coupled, n_coupled,
                                      extra_A_copies, extra_B_copies
                                      : Tries := 200)
   coupled := BuildCoupledPiece (A, B, m_coupled, n_coupled : Tries := Tries);
   pieces := [coupled];
   if extra_A_copies gt 0 then
      Append (~pieces, DirectSum ([A : i in [1..extra_A_copies]]));
   end if;
   if extra_B_copies gt 0 then
      Append (~pieces, DirectSum ([B : i in [1..extra_B_copies]]));
   end if;
   Ni, injs, projs := DirectSum (pieces);
   return Ni, injs, projs, coupled;
end function;

function BuildFacs3Test (A1, B, A2, m1, n1, m2, n2 : Tries := 200)
   assert not IsIsomorphic (A1, A2);
   coupled1 := BuildCoupledPiece (A1, B, m1, n1 : Tries := Tries);
   coupled2 := BuildCoupledPiece (A2, B, m2, n2 : Tries := Tries);
   M1, injs, projs := DirectSum ([coupled1, coupled2]);
   return M1, injs, projs, coupled1, coupled2;
end function;

function BuildFullFacsTest (A1, B, A2, m1, n1, m2, n2,
                                 extra_A1, extra_A2 : Tries := 200)
   assert not IsIsomorphic (A1, A2);
   coupled1 := BuildCoupledPiece (A1, B, m1, n1 : Tries := Tries);
   coupled2 := BuildCoupledPiece (A2, B, m2, n2 : Tries := Tries);

   pieces := [coupled1, coupled2];
   if extra_A1 gt 0 then
      Append (~pieces, DirectSum ([A1 : i in [1..extra_A1]]));
   end if;
   if extra_A2 gt 0 then
      Append (~pieces, DirectSum ([A2 : i in [1..extra_A2]]));
   end if;

   M1, injs, projs := DirectSum (pieces);
   return M1, injs, projs, coupled1, coupled2;
end function;

// t>1 constructions

function BuildT2Test (A1, B1, A2, B2, m1, n1, m2, n2 : Tries := 200)
   assert not IsIsomorphic (B1, B2);
   coupled1 := BuildCoupledPiece (A1, B1, m1, n1 : Tries := Tries);
   coupled2 := BuildCoupledPiece (A2, B2, m2, n2 : Tries := Tries);
   M, injs, projs := DirectSum ([coupled1, coupled2]);
   return M, injs, projs, coupled1, coupled2;
end function;

function BuildT2FullTest (A1, B1, A2, B2, m1, n1, m2, n2,
                               extra_A1, extra_A2 : Tries := 200)
   assert not IsIsomorphic (B1, B2);
   coupled1 := BuildCoupledPiece (A1, B1, m1, n1 : Tries := Tries);
   coupled2 := BuildCoupledPiece (A2, B2, m2, n2 : Tries := Tries);

   pieces := [coupled1, coupled2];
   if extra_A1 gt 0 then
      Append (~pieces, DirectSum ([A1 : i in [1..extra_A1]]));
   end if;
   if extra_A2 gt 0 then
      Append (~pieces, DirectSum ([A2 : i in [1..extra_A2]]));
   end if;

   M, injs, projs := DirectSum (pieces);
   return M, injs, projs, coupled1, coupled2;
end function;

// Glued t=2 example (paper Sec 3.5.2): a generic extension of A + A2 by
// B1 + B2, chosen so that M/B2 and M/B1 have irreducible socles B1 and
// B2. Then every element of the lifted dense sets of M/B2 and M/B1
// contains J(M), so a dense set of J(M) must be added explicitly.

function BuildGluedT2Test (A, A2, B1, B2 : Tries := 200)
   Q := DirectSum ([A, A2]);
   J, injJ := DirectSum ([B1, B2]);
   ext, rho := Ext (Q, J);
   if Dimension (ext) eq 0 then error "Ext = 0 for this (A, A2, B1, B2)"; end if;
   for attempt in [1..Tries] do
      repeat e := Random (ext); until e ne 0;
      M, m1 := ModuleExtension (Q, J, e, rho);
      if LoewyLength (M) ne 2 or
         Dimension (JacobsonRadical (M)) ne Dimension (J) then
         continue;
      end if;
      I1 := sub< M | [m1 (injJ[1] (b)) : b in Basis (B1)] >;
      I2 := sub< M | [m1 (injJ[2] (b)) : b in Basis (B2)] >;
      if IsIrreducible (Socle (quo< M | I2 >)) and
         IsIrreducible (Socle (quo< M | I1 >)) then
         return M;
      end if;
   end for;
   error "failed to build a glued example in", Tries, "attempts";
end function;

// P/J^2(P) for a single projective indecomposable P -- automatically
// Loewy length <= 2, head = the corresponding irreducible (one copy),
// radical = the genuine Ext^1-coupling structure from KG's Ext-quiver.

function LoewyLength2FromProjective (P)
   JP := JacobsonRadical (P);
   J2P := JacobsonRadical (JP);
   M, proj := quo < P | J2P >;
   return M;
end function;

// Combine pieces P_i/J^2(P_i), chosen by index into
// ProjectiveIndecomposables (G, K), via DirectSum.
// indices_with_mult: a list of <i, multiplicity> pairs -- e.g.
// [<1,2>, <2,2>, <3,1>] includes P_1 twice, P_2 twice, P_3 once.

function BuildNonHomogeneousFromProjectives (G, K, indices_with_mult)
   IP := ProjectiveIndecomposables (G, K);
   pieces := [];
   for pair in indices_with_mult do
      i := pair[1];  mult := pair[2];
      Li := LoewyLength2FromProjective (IP[i]);
      pieces cat:= [Li : k in [1..mult]];
   end for;
   M, injs, projs := DirectSum (pieces);
   return M, injs, projs, pieces;
end function;
