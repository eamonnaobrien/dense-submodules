///////////////////////////////////////////////////////////////////////////
// find-loewy-modules.m
//
// Search for moderate-dimensional indecomposable modules arising as
// radical sections of PIMs:
//
//                  J^a(P) / J^b(P)
//
// Input:
//
//     G               permutation group (or other finite Magma group)
//     Characteristics sequence of prime characteristics
//     DimBound        maximum module dimension
//     LoewyBound      STRICT upper bound on Loewy length
//
// Thus LL(M) < LoewyBound.
//
// Output:
//
//     Modules  - list of modules found
//     Data     - parallel list of records describing them
//
// The search:
//
//   * computes irreducibles in each characteristic;
//   * computes predicted PIM dimensions;
//   * constructs PIMs one at a time;
//   * computes their radical series;
//   * considers all radical sections J^a(P)/J^b(P);
//   * keeps those of dimension <= DimBound and LL < LoewyBound;
//   * keeps only indecomposable modules;
//   * removes isomorphic duplicates within each characteristic.
//
// Magma V2.29
///////////////////////////////////////////////////////////////////////////

procedure PrintRunSummary(name, Data)

    if #Data eq 0 then
        printf "%o : no modules retained\n", name;
        return;
    end if;

    chars :=
        Sort(Setseq({
            Data[i]`characteristic
            : i in [1..#Data]
        }));

    for p in chars do

        inds :=
            [
                i : i in [1..#Data] |
                Data[i]`characteristic eq p
            ];

        maxLL :=
            Maximum([
                Data[i]`loewy_length
                : i in inds
            ]);

        mindim :=
            Minimum([
                Data[i]`dimension
                : i in inds |
                Data[i]`loewy_length eq maxLL
            ]);

        maxdim :=
            Maximum([
                Data[i]`dimension
                : i in inds
            ]);

        printf
            "%o  p=%o  #mods=%o  maxLL=%o  minDimAtMaxLL=%o  maxDim=%o\n",
            name,
            p,
            #inds,
            maxLL,
            mindim,
            maxdim;

    end for;

end procedure;


procedure PrintRunSummaryLines(name, Data)

    if #Data eq 0 then
        printf "%o : no modules retained\n", name;
        return;
    end if;

    chars :=
        Sort(Setseq({
            Data[i]`characteristic
            : i in [1..#Data]
        }));

    for p in chars do

        inds :=
            [
                i : i in [1..#Data] |
                Data[i]`characteristic eq p
            ];

        maxLL :=
            Maximum([
                Data[i]`loewy_length
                : i in inds
            ]);

        mindim :=
            Minimum([
                Data[i]`dimension
                : i in inds |
                Data[i]`loewy_length eq maxLL
            ]);

        maxdim :=
            Maximum([
                Data[i]`dimension
                : i in inds
            ]);

        printf
            "%o  p=%o  #mods=%o  maxLL=%o  minDimAtMaxLL=%o  maxDim=%o\n",
            name,
            p,
            #inds,
            maxLL,
            mindim,
            maxdim;

    end for;

end procedure;




procedure PrintRunSummary(name, Mods, Data)

    printf "\n";
    printf "============================================================\n";
    printf "COMPACT RUN SUMMARY: %o\n", name;
    printf "============================================================\n";

    if #Data eq 0 then

        printf "No modules retained.\n";
        return;

    end if;

    chars :=
        Sort(Setseq({
            Data[i]`characteristic
            : i in [1..#Data]
        }));

    printf "%8o %10o %10o %14o %12o\n",
        "p",
        "#mods",
        "max LL",
        "min dim@maxLL",
        "max dim";

    printf "------------------------------------------------------------\n";

    for p in chars do

        inds :=
            [
                i : i in [1..#Data] |
                Data[i]`characteristic eq p
            ];

        maxLL :=
            Maximum([
                Data[i]`loewy_length
                : i in inds
            ]);

        maxLLinds :=
            [
                i : i in inds |
                Data[i]`loewy_length eq maxLL
            ];

        minDimAtMaxLL :=
            Minimum([
                Data[i]`dimension
                : i in maxLLinds
            ]);

        maxDim :=
            Maximum([
                Data[i]`dimension
                : i in inds
            ]);

        printf "%8o %10o %10o %14o %12o\n",
            p,
            #inds,
            maxLL,
            minDimAtMaxLL,
            maxDim;

    end for;

end procedure;

//=========================================================================
// RECORD FORMAT
//=========================================================================

LoewyModuleRF := recformat<
    characteristic  : RngIntElt,
    simple_index    : RngIntElt,
    simple_dimension: RngIntElt,
    pim_index       : RngIntElt,
    pim_dimension   : RngIntElt,
    pim_loewy_length: RngIntElt,
    lower_radical   : RngIntElt,
    upper_radical   : RngIntElt,
    dimension       : RngIntElt,
    loewy_length    : RngIntElt,
    layer_dims      : SeqEnum,
    cf_mults        : SeqEnum
>;


//=========================================================================
// LOEWY LENGTH
//=========================================================================

function LoewyLength(M)

    if Dimension(M) eq 0 then
        return 0;
    end if;

    N := M;
    ll := 0;

    while Dimension(N) gt 0 do

        ll +:= 1;

        R := JacobsonRadical(N);

        if Dimension(R) eq 0 then
            break;
        end if;

        N := R;

    end while;

    return ll;

end function;


//=========================================================================
// RADICAL DIMENSIONS
//=========================================================================

function RadicalDimensions(M)

    dims := [ Dimension(M) ];

    if Dimension(M) eq 0 then
        return dims;
    end if;

    N := M;

    while Dimension(N) gt 0 do

        R := JacobsonRadical(N);

        Append(~dims, Dimension(R));

        if Dimension(R) eq 0 then
            break;
        end if;

        N := R;

    end while;

    return dims;

end function;


//=========================================================================
// RADICAL-LAYER DIMENSIONS
//=========================================================================

function RadicalLayerDimensions(M)

    dims := RadicalDimensions(M);

    return [
        dims[i] - dims[i+1]
        : i in [1..#dims-1]
    ];

end function;


//=========================================================================
// RADICAL CHAIN
//
// Returns
//
//       [ M, J(M), J^2(M), ..., 0 ].
//=========================================================================

function RadicalChain(M)

    rad := [ M ];
    N := M;

    while Dimension(N) gt 0 do

        R := JacobsonRadical(N);

        Append(~rad, R);

        if Dimension(R) eq 0 then
            break;
        end if;

        N := R;

    end while;

    return rad;

end function;


//=========================================================================
// RADICAL SECTION
//
// A = J^a(P), steps = b-a.
//
// Returns
//
//       J^a(P)/J^b(P).
//=========================================================================

function RadicalSection(A, steps)

    assert steps ge 1;

    R := A;

    for i := 1 to steps do

        R := JacobsonRadical(R);

        if Dimension(R) eq 0 then
            break;
        end if;

    end for;

    return quo< A | R >;

end function;


//=========================================================================
// INDECOMPOSABILITY
//=========================================================================

function IsIndecomposableModule(M)

    D := DirectSumDecomposition(M);

    return #D eq 1;

end function;


//=========================================================================
// COMPOSITION FACTOR MULTIPLICITIES
//
// I = list of irreducibles.
//
// Returns [m1,...,mt], where m_i is the multiplicity of I[i].
//=========================================================================

function CompositionFactorMultiplicities(M, I)

    mult := [ 0 : i in [1..#I] ];

    if Dimension(M) eq 0 then
        return mult;
    end if;

    CF := CompositionFactors(M);

    for C in CF do

        found := false;

        for i := 1 to #I do

            if Dimension(C) eq Dimension(I[i]) then

                if IsIsomorphic(C, I[i]) then

                    mult[i] +:= 1;
                    found := true;
                    break;

                end if;

            end if;

        end for;

        assert found;

    end for;

    return mult;

end function;


//=========================================================================
// ISOMORPHIC DUPLICATE TEST
//
// Only compare modules in the same characteristic.
// Cheap invariants are tested first.
//=========================================================================

function ExistingModule(M, p, Modules, Data)

    d := Dimension(M);
    ll := LoewyLength(M);
    layers := RadicalLayerDimensions(M);

    for i := 1 to #Modules do

        if
            Data[i]`characteristic eq p and
            Data[i]`dimension eq d and
            Data[i]`loewy_length eq ll and
            Data[i]`layer_dims eq layers
        then

            if IsIsomorphic(M, Modules[i]) then
                return i;
            end if;

        end if;

    end for;

    return 0;

end function;


//=========================================================================
// MAIN FUNCTION
//=========================================================================

function FindLoewyModules(
    G,
    Characteristics,
    DimBound,
    LoewyBound
)

    assert DimBound gt 0;
    assert LoewyBound gt 1;

    Modules := [* *];
    Data := [* *];

    printf "============================================================\n";
    printf "LOEWY MODULE SEARCH\n";
    printf "============================================================\n";

    printf "Group order               : %o\n", #G;
    printf "Characteristics           : %o\n", Characteristics;
    printf "Dimension bound           : %o\n", DimBound;
    printf "Loewy length condition    : LL < %o\n", LoewyBound;

    printf "\n";


    //---------------------------------------------------------------------
    // Run independently in each characteristic.
    //---------------------------------------------------------------------

    for p in Characteristics do

        printf "\n";
        printf "============================================================\n";
        printf "CHARACTERISTIC %o\n", p;
        printf "============================================================\n";

        assert IsPrime(p);

        K := GF(p);

        //---------------------------------------------------------------
        // Warn about the semisimple case.
        //---------------------------------------------------------------

        if (#G mod p) ne 0 then

            printf
                "WARNING: %o does not divide |G|; KG is semisimple.\n",
                p;

            printf
                "Only Loewy-length 1 modules are expected.\n\n";

        end if;


        //---------------------------------------------------------------
        // Irreducibles.
        //---------------------------------------------------------------

        printf "Computing irreducible modules ...\n";

        time I := IrreducibleModules(G, K);

        printf "Number of irreducibles = %o\n", #I;

        printf "Simple dimensions      = %o\n",
            [ Dimension(X) : X in I ];


        //---------------------------------------------------------------
        // PIM dimensions first.
        //---------------------------------------------------------------

        printf "Computing PIM dimensions ...\n";

        time pdims :=
            ProjectiveIndecomposableDimensions(G, K);

        printf "PIM dimensions         = %o\n\n", pdims;


        //---------------------------------------------------------------
        // Process PIMs one at a time.
        //---------------------------------------------------------------

        for pimno := 1 to #I do

            printf "------------------------------------------------------------\n";
            printf "PIM %o/%o in characteristic %o\n",
                pimno, #I, p;

            printf "simple dimension = %o\n",
                Dimension(I[pimno]);

            printf "PIM dimension    = %o\n",
                pdims[pimno];

            //-----------------------------------------------------------
            // Construct PIM.
            //-----------------------------------------------------------

            printf "Constructing PIM ...\n";

            time P :=
                ProjectiveIndecomposableModule(I[pimno]);

            assert Dimension(P) eq pdims[pimno];


            //-----------------------------------------------------------
            // Radical chain.
            //-----------------------------------------------------------

            printf "Computing radical series ...\n";

            time rad := RadicalChain(P);

            pimLL := #rad - 1;

            raddims :=
                [ Dimension(X) : X in rad ];

            layerdims :=
                [
                    raddims[i] - raddims[i+1]
                    : i in [1..#raddims-1]
                ];

            printf "PIM Loewy length = %o\n", pimLL;
            printf "PIM radical dims = %o\n", raddims;
            printf "PIM layer dims   = %o\n", layerdims;


            //-----------------------------------------------------------
            // If the entire PIM is already within bounds, the following
            // section loop includes it automatically as J^0/J^LL.
            //-----------------------------------------------------------

            newForPIM := 0;


            //-----------------------------------------------------------
            // Radical sections J^a(P)/J^b(P).
            //-----------------------------------------------------------

            for a := 0 to pimLL-1 do

                A := rad[a+1];

                if Dimension(A) eq 0 then
                    continue;
                end if;

                //-------------------------------------------------------
                // Since the section has at most b-a radical layers,
                // LL < LoewyBound implies we need only consider
                //
                //       b-a < LoewyBound.
                //-------------------------------------------------------

                maxb :=
                    Minimum(
                        pimLL,
                        a + LoewyBound - 1
                    );

                for b := a+1 to maxb do

                    //---------------------------------------------------
                    // Dimension is known before quotient construction.
                    //---------------------------------------------------

                    d :=
                        Dimension(rad[a+1]) -
                        Dimension(rad[b+1]);

                    if d eq 0 then
                        continue;
                    end if;

                    if d gt DimBound then
                        continue;
                    end if;


                    //---------------------------------------------------
                    // Construct section.
                    //---------------------------------------------------

                    Q :=
                        RadicalSection(
                            A,
                            b-a
                        );

                    assert Dimension(Q) eq d;


                    //---------------------------------------------------
                    // Exact Loewy length.
                    //---------------------------------------------------

                    ll := LoewyLength(Q);

                    if ll ge LoewyBound then
                        continue;
                    end if;


                    //---------------------------------------------------
                    // Keep only indecomposable sections.
                    //---------------------------------------------------

                    if not IsIndecomposableModule(Q) then
                        continue;
                    end if;


                    //---------------------------------------------------
                    // Remove isomorphic duplicates.
                    //---------------------------------------------------

                    old :=
                        ExistingModule(
                            Q,
                            p,
                            Modules,
                            Data
                        );

                    if old ne 0 then
                        continue;
                    end if;


                    //---------------------------------------------------
                    // Record metadata.
                    //---------------------------------------------------

                    layers :=
                        RadicalLayerDimensions(Q);

                    cf :=
                        CompositionFactorMultiplicities(
                            Q,
                            I
                        );

                    Append(~Modules, Q);

                    recdata :=
                        rec< LoewyModuleRF |
                            characteristic   := p,
                            simple_index     := pimno,
                            simple_dimension :=
                                Dimension(I[pimno]),
                            pim_index        := pimno,
                            pim_dimension    := pdims[pimno],
                            pim_loewy_length := pimLL,
                            lower_radical    := a,
                            upper_radical    := b,
                            dimension        := d,
                            loewy_length     := ll,
                            layer_dims       := layers,
                            cf_mults         := cf
                        >;

                    Append(~Data, recdata);

                    newForPIM +:= 1;

                    printf
                        "  KEEP %o: J^%o/J^%o, "
                        cat "dim=%o, LL=%o, layers=%o\n",
                        #Modules,
                        a,
                        b,
                        d,
                        ll,
                        layers;

                end for;

            end for;


            printf
                "Retained %o new modules from this PIM.\n",
                newForPIM;

        end for;

    end for;


    //---------------------------------------------------------------------
    // Final summary.
    //---------------------------------------------------------------------

    printf "\n";
    printf "============================================================\n";
    printf "FINAL SUMMARY\n";
    printf "============================================================\n";

    printf "Number of modules retained = %o\n", #Modules;


    for p in Characteristics do

        indices :=
            [
                i : i in [1..#Data] |
                Data[i]`characteristic eq p
            ];

        if #indices eq 0 then

            printf
                "Characteristic %o: no modules retained.\n",
                p;

            continue;

        end if;


        printf "\nCharacteristic %o:\n", p;

        lengths :=
            Sort(
                Setseq({
                    Data[i]`loewy_length
                    : i in indices
                })
            );

        for ll in lengths do

            J :=
                [
                    i : i in indices |
                    Data[i]`loewy_length eq ll
                ];

            dims :=
                [
                    Data[i]`dimension
                    : i in J
                ];

            printf
                "  LL %2o : %3o modules; "
                cat "dimensions %o..%o\n",
                ll,
                #J,
                Minimum(dims),
                Maximum(dims);

        end for;

    end for;


    return Modules, Data;

end function;


//=========================================================================
// HELPER: PRINT DETAILED RESULT TABLE
//=========================================================================

procedure PrintLoewyModuleData(Data)

    printf "\n";
    printf "============================================================\n";
    printf "DETAILED RESULTS\n";
    printf "============================================================\n";

    for i := 1 to #Data do

        D := Data[i];

        printf
            "%4o: p=%2o  P=%2o  J^%o/J^%o  "
            cat "dim=%3o  LL=%2o  layers=%o\n",
            i,
            D`characteristic,
            D`pim_index,
            D`lower_radical,
            D`upper_radical,
            D`dimension,
            D`loewy_length,
            D`layer_dims;

    end for;

end procedure;


//=========================================================================
// EXAMPLE
//=========================================================================

// Example:

/* 
 G := AlternatingGroup(6);

Mods, Data := FindLoewyModules(
    G,
    [2,3,5],
     150,
     10
);

PrintLoewyModuleData(Data);

// The actual module numbered i is:     
Mods[3];
// Its metadata is:      
Data[3];

Dimension(Mods[3]);
Data[3]`characteristic;
Data[3]`loewy_length;
Data[3]`layer_dims;

*/


