// run-loewy-examples.m
// Run DenseSubmodules on the modules found by FindLoewyModules for a group G,
// and check each dense set: VerifyDense if the submodule lattice can be
// constructed, otherwise SpotCheckDense. Errors are caught and reported.
//
// Run from the code directory:   magma tests/run-loewy-examples.m

AttachSpec ("Dense.spec");
load "tests/find-loewy-modules.m";

// ---- parameters ------------------------------------------------------
G := PSL (3, 4);        // the group
Chars := [2];            // characteristics
DimBound := 150;         // maximum dimension of a module
LoewyBound := 10;        // keep modules of Loewy length < LoewyBound
MinLoewy := 2;           // skip modules of smaller Loewy length (1 = keep all)
SubLimit := 10^5;        // VerifyDense: give up if more submodules than this
// SetVerbose ("Dense", 1);
// ----------------------------------------------------------------------

Mods, Data := FindLoewyModules (G, Chars, DimBound, LoewyBound);
PrintLoewyModuleData (Data);

results := [* *];

for i in [1..#Mods] do
   M := Mods[i];
   D := Data[i];
   if D`loewy_length lt MinLoewy then continue; end if;

   name := Sprintf ("%o: p=%o P=%o J^%o/J^%o dim=%o LL=%o", i,
      D`characteristic, D`pim_index, D`lower_radical, D`upper_radical,
      D`dimension, D`loewy_length);
   printf "\n%o\n", name;

   // 1. the dense set
   built := false;
   t := Cputime ();
   try
      mods := DenseSubmodules (M);
      built := true;
   catch e
      msg := e`Object;
   end try;
   tD := Cputime (t);

   if not built then
      printf "   DenseSubmodules FAILED after %o s: %o\n", tD, msg;
      Append (~results, <name, "DenseSubmodules failed", tD, msg>);
   else
      printf "   |S| = %o, time %o s\n", #mods, tD;

      // 2. verify: VerifyDense, or SpotCheckDense if that fails
      t := Cputime ();
      check := "VerifyDense";
      try
         ok, how := VerifyDense (M, mods : SubLimit := SubLimit);
      catch e
         printf "   VerifyDense failed (%o); using SpotCheckDense\n", e`Object;
         check := "SpotCheckDense";
         try
            ok, how := SpotCheckDense (M, mods);
         catch e2
            check := "SpotCheckDense failed";
            ok := false;
            how := e2`Object;
         end try;
      end try;
      tV := Cputime (t);
      printf "   %o: %o (%o), %o s\n", check, ok, how, tV;
      Append (~results, <name, check, tD, Sprintf ("|S| = %o, %o, %o", #mods, ok, how)>);
   end if;
end for;

// ---- summary ---------------------------------------------------------
printf "\n==== Summary ====\n";
for r in results do
   printf "%o\n   %o; DenseSubmodules %o s; %o\n", r[1], r[2], r[3], r[4];
end for;
nfail := #[r : r in results | r[2] eq "DenseSubmodules failed"];
nbad := #[r : r in results | r[2] ne "DenseSubmodules failed" and
          Position (r[4], ", false,") gt 0];
printf "%o modules: %o DenseSubmodules failures, %o failed checks\n",
   #results, nfail, nbad;

quit;
