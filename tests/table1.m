// Generates Table 1 of the paper.
// Run from the code directory:  magma tests/table1.m > table1.log
// Takes about 4 hours on a laptop: most of it is the spot checks (about 2
// hours, nearly 1 hour for P_1) and the invariance test for P_1 (about 1.5
// hours). The figures in the paper are from a fresh Magma session.
AttachSpec ("Dense.spec"); load "tests/find-loewy-modules.m"; load "tests/table-examples.m";
ex := PaperTableExamples ();

// |S| and t for all 10 rows, each dense set spot-checked
SetVerbose ("Dense", 1);
rows := TableRows (ex : SpotCheck := true);
PrintTable (rows); PrintLaTeXRows (rows);
SetVerbose ("Dense", 0);

// columns "with test" for the last three rows
rowsT := TableRows ([* ex[i] : i in [8..10] *] : WithTest := true);
PrintTable (rowsT); PrintLaTeXRows (rowsT);

// regression tests
for p in [2, 3, 5] do res := RunAllTests (p); end for;
quit;
