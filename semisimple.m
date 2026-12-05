freeze;

// semisimple.m -- dense sets of semisimple modules (paper, Sec 2)

import "basics.m": SubmodulesToSubspaces, MyHomogeneousComponents;

function PointsInGeneralPosition (M, D)
   if #D eq 1 then return D; end if;
   S := SubmodulesToSubspaces (M, D);

   L := [];
   for w in Basis (D[1]) do
      image := [M | w];
      for j in [2..#D] do
         flag, A := IsIsomorphic (D[1], D[j]);
         assert flag;
         im := w * A;
         im := D[j] ! Eltseq (im);
         Append (~image, im);
      end for;
      Append (~L, Eltseq (&+image));
   end for;
   V := VectorSpace (M);
   s := sub<V | L>;
   S := S cat [s];
   S := [sub <M | [Eltseq (v): v in Basis (s)]>: s in S];
   return S;
end function;

// write every element of basis of last space as a sum of 
// vectors from the remaining spaces 

function DirectDecomposition (spaces)
   W := spaces[#spaces];
   d := Dimension (spaces[1]);
   if #spaces gt 1 then Prune (~spaces); end if;
   m := #spaces; 
   B := [Basis (s): s in spaces];
   V := VectorSpaceWithBasis (&cat (B));
   D := []; 
   WB := Basis (W);
   for b in WB do 
      coords := Coordinates (V, b);
      index := [[(i - 1) * d + 1..i * d]: i in [1..m]];
      parts := [[coords[i]: i in index[j]]: j in [1..#index]];
      Append (~D, parts);
   end for;
   return D, B;
end function;

// direct summands of M are (absolutely) irreducible 
function IrreducibleCase (M)
   V := VectorSpace (M);

   I := DirectSumDecomposition (M);
   mods := PointsInGeneralPosition (M, I);
   pts := SubmodulesToSubspaces (M, mods);
   
   W_k := I[#I];
   absolute, C := IsAbsolutelyIrreducible (W_k);
   
   if absolute eq false then 
      V_k := VectorSpace (W_k);
      
      parts, B := DirectDecomposition (pts);
      k := #parts[1];
      basis := [];
      for i in [1..#parts] do
         part := parts[i];
         part[k] := Eltseq (V_k!part[k] * C);
         Append (~basis, &+[&+[part[i][j] * B[i][j]: j in [1..#B[i]]]: i in [1..#part]]);
      end for;
      M_add := sub< M | basis>;
      Append (~mods, M_add);
      W_add := sub <V | basis>; 
      Append (~pts, W_add);
   end if;
   return mods, pts;
end function;
   
// M is semisimple 
function SemisimpleCase (M)
   assert IsSemisimple (M);
   C := MyHomogeneousComponents (M);
   
   mods := [];
   for i in [1..#C] do
      A := &+C[i];
      modsA := IrreducibleCase (A);
      mods cat:= [sub<M | p>: p in modsA]; 
   end for;
   
   spaces := SubmodulesToSubspaces (M, mods);
   return spaces, mods;
end function;
