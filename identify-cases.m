freeze;

// identify-cases.m -- the cases of Loewy length 2

import "basics.m": MyHomogeneousComponents;

function IsIrreducibleQCase (M)
   if LoewyLength (M) ne 2 then return false, _; end if;
   J := JacobsonRadical (M);
   Q, proj := quo< M | J>;
   return IsIrreducible (Q), J;
end function;

// are both J and Q := M / J homogeneous?
// (summands need not be absolutely irreducible; the case Q irreducible
// is caught earlier in LoewyLength2, so here #summands of Q is > 1;
// J may be irreducible)
function IsHomJHomQCase_General (M)
   if LoewyLength (M) ne 2 then return false; end if;
   J := JacobsonRadical (M);
   Q, proj := quo< M | J>;
   a := MyHomogeneousComponents (Q);
   b := MyHomogeneousComponents (J);
   return #a eq 1 and #b eq 1;
end function;

function IsGeneralCase (M)
   if LoewyLength (M) ne 2 then return false; end if;
   J := JacobsonRadical (M);
   Q, proj := quo < M | J>;
   HQ := MyHomogeneousComponents (Q);
   HJ := MyHomogeneousComponents (J);
   return #HQ gt 1 or #HJ gt 1;
end function;
