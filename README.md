# Hamilton decompositions on cyclic groups of prime-power order and on odd prisms

[Peiwei Wu](https://orcid.org/0009-0008-3096-1669) and [Qian Peng](https://orcid.org/0009-0009-2486-2485)  
Correspondence to [Qian Peng](mailto:qianpeng@student.unimelb.edu.au)  
December 22, 2026 · Version 1.0.0

[Read the paper](main.pdf) · [LaTeX source](main.tex) · [Finite verification](verify.py) · [Repository](https://github.com/zxcipo753/alspach-cyclic-prime-powers-odd-prisms)

## Results

A Hamilton decomposition of a graph of valency $2d$ partitions its edges into $d$ spanning cycles. The paper proves two cases of [Alspach's Research Problem 59](https://doi.org/10.1016/0012-365X(84)90041-4).

**Theorem A.** For every prime $p$ and every $k\ge 1$, every connected simple Cayley graph of positive even valency on $C_{p^k}$ has a Hamilton decomposition. This includes all powers of two.

**Theorem B.** For every odd prime $p$ and every $a\ge 1$, let $X$ be a connected simple odd-valent Cayley graph on $C_{p^a}\oplus C_2$. Then $X\square K_2$ has a Hamilton decomposition. The prism has $4p^a$ vertices. A projected direction can have either lift or both lifts, independently at each order, subject to connectivity.

The general conjecture remains open for noncyclic abelian groups and for cyclic groups of order divisible by more than one prime.

## Reading the proof

- Section 1 treats odd prime powers by prescribing edges at selected midpoints.
- Sections 2–5 first arrange the four-vertex cells of a prism and then join the paths inside them. Separate arguments handle sparse and dense rows.
- Sections 6–7 describe the induction for powers of two. One of two reserved edges is used to join copies, and copies of the other supply both new reserves.
- Sections 8–11 cover all remaining gaps between successive orders. The bounds in Section 9 apply from height 2048 onward. Heights 128, 256, 512 and 1024 are treated individually.
- Section 12 assembles the induction and identifies the finite computations used in the proof.

## Reproduction

Compile the standalone source with Tectonic. The three diagrams are drawn in the source.

```sh
tectonic -X compile main.tex
```

Run the verifier with Python 3.8 or later. It uses only the standard library, contains all its certificates and reads no data files. The following command runs all checks in one process.

```sh
OMP_NUM_THREADS=1 nice -n 20 python3 -I -B -W error verify.py
```

The checks are explicit and also run under Python optimization.

```sh
OMP_NUM_THREADS=1 nice -n 20 python3 -I -B -O -W error verify.py
```

A successful run exits with status 0 and ends with `All finite assertions and listed reconstruction tests passed.` A failed check raises an exception.

| Part of the proof | What the verifier checks |
| --- | --- |
| Odd-order rows | 167 short-period records, 6,190 gap tests, 86 one-direction examples representing the periods, and three transition tables for two directions |
| Cell contacts | 64 closures on two squares, 6,684 transitions and 567 closures for folded contacts, and 2,688 assignments at height nine |
| Prism extensions | 118 small prism inputs, 376 ordinary branch cases and 32 additional choices at length four, and the initial, transition and termination conditions for 187 sets at each parity in the rail induction |
| Dyadic rows | All generating subsets through height 32, four-height constraints, reflected demands at 64, and 1,079,960 configurations for continuing past 64 |
| Intermediate heights | 906,192 six-length sets, 16,896 crowded-layer demands, 32,748 and 32,768 even-layer cases, and the explicit fifteen triples in Section 11.2 |

For the height-64 and height-128 packings, the verifier orders the two endpoints of each eligible edge and chooses the lexicographically first pair. With this rule the height-64 output is `(30856, 1079960, 167)`. The first two numbers count indexed rows and configurations. The third counts cases sent to a second search. Every outstanding antipodal requirement must have a witness.

The script also reconstructs selected larger graphs, including a decomposition of 120,832 edges into 59 Hamilton cycles. The reductions to the finite checks, the unbounded inductions and the counting arguments are proved in the paper. The verifier does not perform a proof-assistant formalization.

## Citation

Use [CITATION.cff](CITATION.cff) for the preferred citation. [The deposit metadata](.zenodo.json) describe the preprint and identify the manuscript as the default preview.
