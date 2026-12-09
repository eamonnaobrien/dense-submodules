// construct 144 representations for PSL(2, 16)  
// construct dense sets for some of these 

AttachSpec ("Dense.spec");
load "tests/find-loewy-modules.m";
Mods, Data := FindLoewyModules (PSL (2, 16), [2, 3, 5], 150, 10);
#Mods;        // 144
Data[23];     // record for module 23: 
              // p, PIM index, a, b, dimension, Loewy length, layers;

for i in [1..10] do
   time D := DenseSubmodules (Mods[i]);
   "i = ", i, "#D = ", #D;
end for;


