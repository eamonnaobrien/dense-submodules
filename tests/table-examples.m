///////////////////////////////////////////////////////////////////////////
// table-examples.m -- the examples of Table 1 of the paper
//
//    AttachSpec ("Dense.spec");
//    load "tests/find-loewy-modules.m";
//    load "tests/table-examples.m";
//
//    ex := DefaultExamples ();          // list of <name, module> pairs
//    rows := TableRows (ex);            // runs DenseSubmodules on each
//    PrintTable (rows);
//    PrintLaTeXRows (rows);
//
//    ex2 := LoewyLength2Examples ();   // large examples of Loewy length 2
//
//    // the modules of Table 1, with a probabilistic check of density
//    rows := TableRows (PaperTableExamples () : SpotCheck := true);
//    // (all ten rows; the 3.A6 row takes about 12 minutes)
//  
//    ex := PaperTableExamples ();
//    rows := TableRows ([* ex[i] : i in [1..3] *] : WithTest := true); 
//    PrintTable (rows);
//    PrintLaTeXRows (rows);
//
// Each row records: d, q, the Loewy length, the number of submodules (exact
// if SubmoduleLattice finishes within CountLimit submodules, otherwise a
// lower bound from the radical and socle layers), the size of the dense set and
// the time for DenseSubmodules; optionally also the size and time with the
// invariance test on, and whether VerifyDense confirmed the result.
//
// Single modules:  row := TableRow ("my example", M : WithTest := true);
///////////////////////////////////////////////////////////////////////////

// ------------------------------------------------------------------------
// Counting submodules
// ------------------------------------------------------------------------

// the Gaussian binomial coefficient [m choose k]_Q
function GaussianBinomial (m, k, Q)
   if k lt 0 or k gt m then return 0; end if;
   num := 1; den := 1;
   for i in [0..k - 1] do
      num *:= Q^(m - i) - 1;
      den *:= Q^(i + 1) - 1;
   end for;
   return num div den;
end function;

// the number of submodules of the semisimple module S: if S is the direct
// sum of components X_i^(m_i) with End(X_i) = GF(q^(e_i)), this is the
// product over i of sum_k [m_i choose k]_(q^(e_i))
function SemisimpleSubmoduleCount (S)
   if Dimension (S) eq 0 then return 1; end if;
   q := #BaseRing (S);
   types := [];
   mults := [];
   for X in IndecomposableSummands (S) do
      j := 0;
      for i in [1..#types] do
         if Dimension (types[i]) eq Dimension (X) and IsIsomorphic (types[i], X) then
            j := i; break;
         end if;
      end for;
      if j eq 0 then
         Append (~types, X); Append (~mults, 1);
      else
         mults[j] +:= 1;
      end if;
   end for;
   count := 1;
   for i in [1..#types] do
      Q := q^Dimension (AHom (types[i], types[i]));
      count *:= &+[GaussianBinomial (mults[i], k, Q) : k in [0..mults[i]]];
   end for;
   return count;
end function;

// a lower bound for the number of submodules of M. If X > Y are
// submodules, every submodule of X / Y gives a submodule of M between Y and
// X. The intervals [J^(i+1)(M), J^i(M)] of the radical series share only
// their end points, so M has at least
//    sum_i #submodules (J^i / J^(i+1)) - (l - 1)
// submodules, where l is the Loewy length; similarly for the socle series.
// The larger of the two bounds is returned.
function SeriesBound (series)
   // series: the radical series M = X_0 > X_1 > ... > X_l = 0, each term a
   // submodule of the one before (JacobsonSeries)
   l := #series - 1;
   return &+[SemisimpleSubmoduleCount (quo< series[i] | series[i + 1] >) :
             i in [1..l]] - (l - 1);
end function;

// The socle layers of M are dual to the radical layers of Dual (M), and a
// semisimple module has as many submodules as its dual, so the socle bound
// is the radical bound for Dual (M).
function SubmoduleCountLowerBound (M)
   return Maximum (SeriesBound (JacobsonSeries (M)),
                   SeriesBound (JacobsonSeries (Dual (M))));
end function;

// the number of submodules of M, and whether it is exact (otherwise a
// lower bound)
function SubmoduleCount (M : CountLimit := 10^5)
   if IsSemisimple (M) then
      return SemisimpleSubmoduleCount (M), true;
   end if;
   L, complete := SubmoduleLattice (M : Limit := CountLimit);
   if complete then return #L, true; end if;
   // L is incomplete: M has at least #L + 1 submodules
   return Maximum (SubmoduleCountLowerBound (M), #L + 1), false;
end function;

// a short description of a count: the number itself if it is small,
// otherwise its two leading digits and order of magnitude (truncated, so
// still a valid lower bound)
function LeadingDigits (n)
   k := Ilog (10, n);
   lead := n div 10^(k - 1);
   return lead div 10, lead mod 10, k;
end function;

function FormatCount (n, exact)
   if n lt 10^6 then
      s := Sprint (n);
   else
      a, b, k := LeadingDigits (n);
      s := Sprintf ("%o.%o*10^%o", a, b, k);
   end if;
   if exact then return s; end if;
   return ">= " cat s;
end function;

// a time in seconds, to 3 significant digits
function FormatTime (t)
   return Sprint (RealField (3) ! t);
end function;

function FormatCountLaTeX (n, exact)
   if n lt 10^6 then
      s := Sprint (n);
   else
      a, b, k := LeadingDigits (n);
      s := Sprintf ("%o.%o\\cdot 10^{%o}", a, b, k);
   end if;
   if exact then return "$" cat s cat "$"; end if;
   return "$\\ge " cat s cat "$";
end function;

// ------------------------------------------------------------------------
// One row of the table
// ------------------------------------------------------------------------

RowRF := recformat<
   name, d, q, ll, count, exact,
   nS, secs,                // DenseSubmodules with default options (seconds)
   nS_test, secs_test,      // with the invariance test on (if WithTest)
   verified                 // "yes", "no", or "-" (not attempted / too many)
>;

// WithTest: also run with the invariance test on (InvariantTestLimit := d);
// Verify: run VerifyDense if the lattice has at most CountLimit submodules
// SpotCheck: if the count is not exact, run SpotCheckDense instead
function TableRow (name, M : WithTest := false, Verify := true,
      CountLimit := 10^5, SpotCheck := false)
   r := rec< RowRF | name := name, d := Dimension (M),
             q := #BaseRing (M), ll := LoewyLength (M),
             nS_test := "-", secs_test := "-", verified := "-" >;
   // nS_test, secs_test and verified are strings, for printing
   printf "\n%o: dimension %o over GF(%o), Loewy length %o\n", name, r`d, r`q, r`ll;

   t := Cputime ();
   mods, spaces := DenseSubmodules (M);
   r`secs := Cputime (t);
   r`nS := #spaces;
   printf "   DenseSubmodules: %o spaces, %o s\n", r`nS, FormatTime (r`secs);

   if WithTest then
      t := Cputime ();
      _, spaces2 := DenseSubmodules (M : InvariantTestLimit := r`d);
      r`secs_test := FormatTime (Cputime (t));
      r`nS_test := Sprint (#spaces2);
      printf "   with invariance test: %o spaces, %o s\n", r`nS_test, r`secs_test;
   end if;

   c, ex := SubmoduleCount (M : CountLimit := CountLimit);
   r`count := c;
   r`exact := ex;
   printf "   submodules: %o\n", FormatCount (r`count, r`exact);

   if Verify and r`exact and not IsSemisimple (M) then
      ok := VerifyDense (M, mods : SubLimit := CountLimit);
      r`verified := ok select "yes" else "NO";
      printf "   VerifyDense: %o\n", r`verified;
   elif SpotCheck and not r`exact and not IsSemisimple (M) then
      t := Cputime ();
      ok, msg := SpotCheckDense (M, mods);
      r`verified := ok select "spot" else "FAIL";
      printf "   SpotCheckDense: %o (%o s)\n", msg, FormatTime (Cputime (t));
   end if;
   return r;
end function;

function TableRows (examples : WithTest := false, Verify := true,
      CountLimit := 10^5, SpotCheck := false)
   rows := [* *];
   for ex in examples do
      try
         Append (~rows, TableRow (ex[1], ex[2] : WithTest := WithTest,
                 Verify := Verify, CountLimit := CountLimit,
                 SpotCheck := SpotCheck));
      catch e
         printf "\n%o: stopped: %o\n", ex[1], e`Object;
      end try;
   end for;
   return rows;
end function;

procedure PrintTable (rows)
   printf "\n%-40o %5o %5o %3o %14o %6o %9o %10o %9o %6o\n",
      "example", "d", "q", "LL", "#submodules", "|S|", "time", "|S| test",
      "time", "check";
   for r in rows do
      printf "%-40o %5o %5o %3o %14o %6o %9o %10o %9o %6o\n",
         r`name, r`d, r`q, r`ll, FormatCount (r`count, r`exact), r`nS,
         FormatTime (r`secs), r`nS_test, r`secs_test, r`verified;
   end for;
end procedure;

// rows for a LaTeX tabular with columns
//    example & d & q & Loewy length & #submodules & |S| & time
procedure PrintLaTeXRows (rows)
   for r in rows do
      printf "%o & %o & %o & %o & %o & %o & %o \\\\\n",
         r`name, r`d, r`q, r`ll, FormatCountLaTeX (r`count, r`exact), r`nS,
         FormatTime (r`secs);
   end for;
end procedure;

// ------------------------------------------------------------------------
// Example modules
// ------------------------------------------------------------------------

// k copies of an irreducible G-module of dimension dimS over GF(p)
function SemisimpleExample (G, p, dimS, k)
   I := [X : X in IrreducibleModules (G, GF (p)) | Dimension (X) eq dimS];
   error if #I eq 0, "no irreducible module of dimension", dimS;
   return DirectSum ([I[1] : i in [1..k]]);
end function;

// J^a(P) / J^b(P) for the PIM P of the irreducible module of dimension dimS
function PIMSection (G, p, dimS, a, b)
   I := [X : X in IrreducibleModules (G, GF (p)) | Dimension (X) eq dimS];
   error if #I eq 0, "no irreducible module of dimension", dimS;
   P := ProjectiveIndecomposableModule (I[1]);
   R := JacobsonSeries (P);
   error if b + 1 gt #R, "the PIM has Loewy length", #R - 1;
   return quo< R[a + 1] | R[b + 1] >;
end function;

// the modules found by FindLoewyModules (find-loewy-modules.m) with given
// dimension and Loewy length
function SelectLoewyModules (Mods, Data, d, ll)
   return [Mods[i] : i in [1..#Mods] |
           Data[i]`dimension eq d and Data[i]`loewy_length eq ll];
end function;

// the k largest modules found by FindLoewyModules with Loewy length >= ll
function LargestLoewyModules (Mods, Data, k, ll)
   inds := [i : i in [1..#Mods] | Data[i]`loewy_length ge ll];
   Sort (~inds, func< i, j | Data[j]`dimension - Data[i]`dimension >);
   return [<Sprintf ("J^%o/J^%o of P_%o, p = %o", Data[i]`lower_radical,
             Data[i]`upper_radical, Data[i]`pim_index, Data[i]`characteristic),
             Mods[i]> : i in inds[1..Minimum (k, #inds)]];
end function;

// a module read from a file (eval Read), or false if it cannot be read
function ModuleFromFile (file)
   try
      M := eval Read (file);
      return true, M;
   catch e
      return false, _;
   end try;
end function;

// The default candidates. Files that cannot be read are skipped.
function DefaultExamples (: Files := ["examples/dim-28-field-8",
      "examples/dim-120-field-25"])
   ex := [* *];

   // semisimple, one homogeneous component of multiplicity 10
   Append (~ex, <"PSL(2,11), 10 copies of the 10-dim. irreducible, GF(7)",
                 SemisimpleExample (PSL (2, 11), 7, 10, 10)>);

   // a Loewy length 2 PIM section with V/J(V) irreducible, and three copies
   // (homogeneous case with multiplicity 3)
   M := PIMSection (PSL (2, 9), 3, 6, 0, 2);
   Append (~ex, <"PSL(2,9), P/J^2(P), GF(3)", M>);
   Append (~ex, <"PSL(2,9), 3 copies of P/J^2(P), GF(3)", DirectSum ([M, M, M])>);

   // PIMs of PSL(2,9) over GF(2) and GF(3): long Loewy length
   Append (~ex, <"PSL(2,9), PIM of the trivial module, GF(2)",
                 PIMSection (PSL (2, 9), 2, 1, 0, 9)>);
   Append (~ex, <"PSL(2,9), PIM of the 4-dim. module, GF(3)",
                 PIMSection (PSL (2, 9), 3, 4, 0, 5)>);

   // files
   for f in Files do
      ok, M := ModuleFromFile (f);
      if ok then Append (~ex, <f, M>); end if;
   end for;
   return ex;
end function;

// PIM sections of PSL(2,16) over GF(2): the k largest with Loewy length
// >= 3 (FindLoewyModules takes a little while)
function PSL216Examples (: k := 4, DimBound := 150)
   Mods, Data := FindLoewyModules (PSL (2, 16), [2], DimBound, 10);
   return LargestLoewyModules (Mods, Data, k, 3);
end function;

// ------------------------------------------------------------------------
// Large examples of Loewy length 2
// ------------------------------------------------------------------------

// the direct sum of the P/J^2(P), over the PIMs P of G over GF(q)
function SumOfPIMHeads (G, q)
   IP := ProjectiveIndecomposables (G, GF (q));
   return DirectSum ([quo< P | JacobsonRadical (JacobsonRadical (P)) > :
                      P in IP]);
end function;

// M written over GF(q^k)
function OverExtension (M, k)
   F := GF (#BaseRing (M)^k);
   return GModule (Group (M), [ChangeRing (ActionGenerator (M, i), F) :
                               i in [1..Nagens (M)]]);
end function;

// append <name, M> to ex, unless the dimension of M exceeds DimBound
procedure AddExample (~ex, name, M, DimBound)
   if Dimension (M) le DimBound then
      Append (~ex, <name, M>);
   else
      printf "%o: dimension %o, skipped\n", name, Dimension (M);
   end if;
end procedure;

// Candidates of Loewy length 2 that are too large for SubmoduleLattice.
// Modules of dimension greater than DimBound are skipped.
function LoewyLength2Examples (: DimBound := 400)
   ex := [* *];
   G := PSL (2, 16);
   A := PIMSection (G, 2, 1, 2, 4);       // J^2/J^4 of P_1, dimension 84
   B := PIMSection (G, 2, 1, 5, 7);       // J^5/J^7 of P_1, dimension 84
   AddExample (~ex, "PSL(2,16), sum of the P/J^2(P), GF(2)",
               SumOfPIMHeads (G, 2), DimBound);
   AddExample (~ex, "PSL(2,16), J^2/J^4 + J^5/J^7 of P_1, GF(2)",
               DirectSum (A, B), DimBound);
   AddExample (~ex, "PSL(2,16), 2 copies of J^2/J^4 of P_1, GF(2)",
               DirectSum (A, A), DimBound);
   AddExample (~ex, "PSL(2,16), J^2/J^4 of P_1, GF(4)",
               OverExtension (A, 2), DimBound);

   // the Mathieu groups M11 and M12 (generators as in libs/pergps)
   M11 := sub< Sym (11) | [10, 8, 11, 4, 7, 6, 5, 2, 9, 1, 3],
                          [4, 11, 3, 7, 5, 1, 6, 8, 2, 9, 10] >;
   M12 := sub< Sym (12) | (1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11),
                          (1, 9)(2, 6)(4, 5)(7, 8),
                          (1, 10)(2, 5)(3, 7)(4, 8)(6, 9)(11, 12) >;
   assert #M11 eq 7920 and #M12 eq 95040;
   for t in [<"A8", Alt (8), 2>, <"PSL(3,4)", PSL (3, 4), 2>,
             <"M11", M11, 3>, <"M12", M12, 2>] do
      try
         AddExample (~ex, Sprintf ("%o, sum of the P/J^2(P), GF(%o)", t[1], t[3]),
                     SumOfPIMHeads (t[2], t[3]), DimBound);
      catch e
         printf "%o: %o\n", t[1], e`Object;
      end try;
   end for;
   return ex;
end function;

// 3.A6 <= SL(3, 4), and the GF(3)G-module (P_1/J^2)^2 + (P_2/J^2)^3 +
// (P_3/J^2)^4 + (P_4/J^2)^5 of dimension 224 and Loewy length 2
function ThreeA6Example ()
   W := GF (2, 2).1;
   G := MatrixGroup< 3, GF (2, 2) |
      Matrix (GF (2, 2), 3, 3, [1, 0, 0, 0, 1, 0, W, W, 1]),
      Matrix (GF (2, 2), 3, 3, [1, W^2, W, 1, 1, 0, W, 0, 1]),
      ScalarMatrix (GF (2, 2), 3, W) >;
   assert #G eq 1080;
   P := ProjectiveIndecomposables (G, GF (3));
   L := [quo< X | JacobsonRadical (JacobsonRadical (X)) > : X in P];
   return DirectSum ([L[i] : j in [1..i + 1], i in [1..4]]);
end function;

// The last row of Table 1: the projective cover P_1 of the trivial
// GF(2)PSL(2,16)-module; dimension 240, Loewy length 9
function TableP1Example ()
   G := PSL (2, 16);
   P := ProjectiveIndecomposableModule (TrivialModule (G, GF (2)));
   assert Dimension (P) eq 240;
   return P;
end function;

// The ten modules of Table 1 in the paper, in order. For the "with test"
// columns of the last three rows (slow: the last takes about 100 minutes):
//    ex := PaperTableExamples ();
//    rows := TableRows ([* ex[i] : i in [8..10] *] : WithTest := true);
function PaperTableExamples ()
   ex := [* *];
   Append (~ex, <"PSL(2,11), 10 copies of the 10-dim. irreducible, GF(7)",
                 SemisimpleExample (PSL (2, 11), 7, 10, 10)>);
   Append (~ex, <"A8, sum of the P/J^2(P), GF(2)", SumOfPIMHeads (Alt (8), 2)>);
   Append (~ex, <"3.A6, sum of the (P_i/J^2(P_i))^(i+1), GF(3)", ThreeA6Example ()>);
   Append (~ex, <"PSL(3,4), sum of the P/J^2(P), GF(2)", SumOfPIMHeads (PSL (3, 4), 2)>);
   G := PSL (2, 16);
   Append (~ex, <"PSL(2,16), sum of the P/J^2(P), GF(2)", SumOfPIMHeads (G, 2)>);
   A := PIMSection (G, 2, 1, 2, 4);       // J^2/J^4 of P_1
   Append (~ex, <"PSL(2,16), 2 copies of J^2/J^4 of P_1, GF(2)", DirectSum (A, A)>);
   Append (~ex, <"PSL(2,16), J^2/J^4 of P_1, GF(4)", OverExtension (A, 2)>);
   // P_4: the PIM of dimension 256 (cover of a non-projective 16-dim. irreducible)
   P4 := [P : P in ProjectiveIndecomposables (G, GF (2)) | Dimension (P) eq 256];
   assert #P4 eq 1;
   R := JacobsonSeries (P4[1]);
   Append (~ex, <"PSL(2,16), J^1/J^6 of P_4, GF(2)", quo< R[2] | R[7] >>);
   Append (~ex, <"PSL(2,16), J^3/J^8 of P_4, GF(2)", quo< R[4] | R[9] >>);
   Append (~ex, <"PSL(2,16), P_1, GF(2)", TableP1Example ()>);
   assert #ex eq 10;
   return ex;
end function;
