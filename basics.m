freeze;

// basics.m -- utilities used throughout the package

declare verbose Dense, 2;
// level 1: the path through the algorithm (cases of Loewy length 2, the
//          recursion of Algorithm 1, the size of the variety and how it
//          is processed);
// level 2: also the progress of the sampling, and details of the general
//          case of Loewy length 2.

// given submodules of M, return the corresponding subspaces
function SubmodulesToSubspaces (M, S)
   V := VectorSpace (M);
   U := [* *];
   for i in [1..#S] do
      B := [Eltseq (M!b): b in Basis (S[i])];
      B := [V!x: x in B];
      B := sub<V | B>;
      Append (~U, B);
   end for;
   return [x :x in U];
end function;

// select different types from S based on MyCompare function --
// typical case IsIsomorphic
function DifferentOnes (S, MyCompare)
   if #S le 1 then return S, [i : i in [1..#S]]; end if;
   D := [S[1]];
   for i in [2..#S] do
     if forall {j : j in [1..#D] |
                 MyCompare (S[i], D[j]) eq false}  then
        Append (~D, S[i]);
     end if;
   end for;
   pos := [Position (S, D[i]) : i in [1..#D]];
   return D, pos;
end function;

// set up homogeneous components of module M
function MyHomogeneousComponents (M)
   I := IndecomposableSummands (M);
   T, pos := DifferentOnes (I, IsIsomorphic);

   L := [* *];
   for index in pos do
      X := [x : x in I | IsIsomorphic (I[index], x)];
      Append (~L, X);
   end for;
   L := [x : x in L];
   return L, T;
end function;

function MyChangeBasis (M)
   J := JacobsonRadical (M);
   Q, proj := quo < M | J>;
   CQ := MyHomogeneousComponents (Q);

   COB := [];
   for cc in [1..#CQ] do
      AA := CQ[cc];
      isom := [mat where _, mat := IsIsomorphic (AA[1], AA[j]): j in [1..#AA]];
      AA := [* Basis (AA[i]): i in [1..#AA] *];
      A := AA[1];
      CB := [[Eltseq ((Q!a) @@ proj): a in A]];

      C := CQ[cc];
      for i in [2..#AA] do
         mat := isom[i];
         B := [a * mat: a in A];
         B := [C[i]!Eltseq (b): b in B];
         assert C[i] eq sub < C[i] | B>;
         BB := [Eltseq ((Q!b) @@ proj): b in B];
         Append (~CB, BB);
      end for;
      Append (~COB, CB);
   end for;
   COB_Q := &cat (COB);

   CJ := MyHomogeneousComponents (J);
   COB_J := [];
   for cc in [1..#CJ] do
      AA := CJ[cc];
      isom := [mat where _, mat := IsIsomorphic (AA[1], AA[j]): j in [1..#AA]];
      AA := [* Basis (AA[i]): i in [1..#AA] *];
      A := AA[1];
      CB := [[Eltseq ((M!a)): a in A]];

      C := CJ[cc];
      for i in [2..#AA] do
         mat := isom[i];
         B := [a * mat: a in A];
         B := [C[i]!Eltseq (b): b in B];
         assert C[i] eq sub < C[i] | B>;
         BB := [Eltseq ((M!b)): b in B];
         Append (~CB, BB);
      end for;
      Append (~COB_J, CB);
   end for;
   COB_J := &cat (COB_J);

   COB := COB_Q cat COB_J;

   CB := &cat (COB);

   CB := Matrix (CB);
   P := Generic (ActionGroup (M));
   CB := P!CB;
   G := ActionGroup (M);

   G := G^(CB^-1);
   M := GModule (G);
   return M, CB, G;
end function;

intrinsic JacobsonSeries (M :: ModGrp) -> SeqEnum
{The Jacobson series [M, J(M), J^2(M), ..., 0] of M}
   J := JacobsonRadical (M);
   L := [M, J];
   while Dimension (J) ne 0 do
      J := JacobsonRadical (J);
      Append (~L, J);
   end while;
   return L;
end intrinsic;

intrinsic LoewyLength (M :: ModGrp) -> RngIntElt
{The Loewy length of M: the least l with J^l(M) = 0}
   return #JacobsonSeries (M) - 1;
end intrinsic;

// construct a BSGS and an FP presentation for the action group of Gmod;
// success is false if the basic orbits are too large
function PrepareModule (Gmod: MaxBasicOrbit := 10^5)
   if Nagens (Gmod) eq 0 then return true, Gmod; end if;
   G := ActionGroup (Gmod);

   if HasBSGS (G) then
      BO := BasicOrbitLengths (G);
      if Maximum (BO) lt MaxBasicOrbit then
         F := FPGroupStrong (G);
         return true, Gmod;
      end if;
   end if;

   vprint Dense, 2: "PrepareModule: LMGOrder";
   o := LMGOrder (G);
   vprintf Dense, 2: "PrepareModule: |G| = %o; LMGBase\n", o;
   B := LMGBase (G: SRBase := true);
   success := false;
   if B cmpeq <> then vprint Dense, 2: "PrepareModule: no base"; end if;
   if B cmpne <> then
      G`Base := B;
      // RandomSchreierBounded gives up as soon as a basic orbit exceeds the
      // bound; RandomSchreier could run (practically) forever on a large K
      // before the orbit lengths are checked
      vprintf Dense, 2: "PrepareModule: base of length %o; RandomSchreierBounded (%o)\n",
         #B, MaxBasicOrbit;
      if RandomSchreierBounded (G, MaxBasicOrbit) then
         BO := BasicOrbitLengths (G);
         vprintf Dense, 2: "PrepareModule: basic orbit lengths %o\n", BO;
         if Maximum (BO) lt MaxBasicOrbit then
            vprint Dense, 2: "PrepareModule: FPGroupStrong";
            F := FPGroupStrong (G);
            success := true;
         end if;
      end if;
   end if;
   return success, Gmod;
end function;
