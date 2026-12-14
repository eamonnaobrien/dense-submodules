# DenseSubmodules

Magma code accompanying

> C.R. Leedham-Green and E.A. O'Brien, *Constructing a dense set of submodules*, preprint, 2026. https://arxiv.org/abs/2612.17763

Let G be a subgroup of GL(d, q) and V its natural module. A set S of
G-submodules of V is *dense* if every element of GL(V) that preserves each
element of S also preserves every G-submodule of V. The main function,
`DenseSubmodules`, constructs a dense set of submodules of a GF(q)G-module of
arbitrary Loewy length and, optionally, the *closure* of G: the subgroup of
GL(V) that preserves every G-submodule of V. A dense set is often far smaller
than the submodule lattice.

## Requirements

Magma V2.29 or later.

## Loading the package

Start Magma in this directory and attach the package:

```
AttachSpec ("Dense.spec");
```

## Examples

A dense set for the permutation module of Alt(5) over GF(2), checked against
the full submodule lattice:

```
G := Alt (5);
M := PermutationModule (G, GF(2));
S, spaces := DenseSubmodules (M);
#S;
VerifyDense (M, S);
```

`DenseSubmodules` returns the dense set as a sequence of submodules and as a
sequence of subspaces of `VectorSpace (M)`. With `Closure := true` it also
returns the closure of G:

```
M := DirectSum ([PermutationModule (Alt (5), GF(2)) : i in [1..3]]);
S, spaces, K := DenseSubmodules (M : Closure := true);
#S, #K;
```

Modules stored in the `examples` directory are read as follows:

```
M := eval Read ("examples/dim-28-field-8");
LoewyLength (M);
S := DenseSubmodules (M);
SpotCheckDense (M, S);
```

`VerifyDense` compares with the full submodule lattice, so is practical only
for small modules; `SpotCheckDense` is a probabilistic check for larger ones.
`SetVerbose ("Dense", 1)` reports progress.

The file `examples/paper-example` contains the intersection example of the paper:
it constructs dense sets for a group G and a random conjugate H, and from
them the intersection of G and H.

## Tests and Table 1

```
RunAllTests (2);   // regression tests over GF(2); also try 3 and 5
```

The script `tests/table1.m` regenerates Table 1 of the paper (about 4 hours):

```
magma tests/table1.m > table1.log
```

## Contents

| | |
|---|---|
| `Dense.spec`, `*.m` | the package |
| `examples` | sample modules, named `dim-d-field-q`; see `examples/README` |
| `tests` | `table1.m`, which regenerates Table 1, with `table-examples.m` and `find-loewy-modules.m`; `run-loewy-examples.m`; `run-examples.sh`, which runs the modules in `examples` |

December 2026 
