# Erdős Problem #23: Locally Balanced Weighted Three-Colourings

[![Lean 4](https://img.shields.io/badge/Lean%204-v4.25.0-4B5563)](lean/lean-toolchain)

**Status: Lean-verified partial result. The general conjecture remains open.**

## Result

In a finite triangle-free graph with nonnegative vertex weights of total one,
suppose there is a proper three-colouring such that each vertex has equal
weighted degree into the other two colours. The colour classes may have
different masses, and the common degree may vary by vertex. Then some cut
leaves monochromatic edge weight at most 1/25, where an edge's weight is the
product of its endpoints' weights. For uniform weights this gives the
Erdős #23 bound of at most N²/25 deletions in this class.

The equal-cardinality, unweighted locally balanced case was already proved by
[Adrian Sorbalo](https://certxiv.org/abs/certxiv:2612.00021)
([Lean statement](https://github.com/adsor27/erdos23-lean4-reduction/blob/main/Erdos23/erdos23-3col-balanced-master.lean#L1632-L1639)).
The result here removes the equal-class requirement and allows real vertex
weights. It does not settle arbitrary three-colourings or arbitrary triangle-free
graphs, and does not claim a sharp constant for the subclass.

## Repository

- [Paper PDF](paper/main.pdf) · [LaTeX source](paper/main.tex) · [Proof (English)](paper/proof.md) · [中文证明](paper/proof.zh-CN.md)
- [Complete Lean formalization](lean/Tripartite.lean):
  `LocalBalance23.Graph.exact_bound` formalizes existence of the cut, including
  the graph summations, not just the numerical bound.
- [Lean verification log](verification/lean-check.txt): exit code 0,
  no `sorry`, only `propext`, `Classical.choice`, and `Quot.sound`.
- [Exact finite sanity check](verification/check_tripartite24.cpp):
  24 vertices, 72 edges, exact MaxCut 56. This example is not the proof.

## Reproduce

```bash
cd lean
lake update
lake exe cache get
lake env lean Tripartite.lean
```

For the independent finite check, from the repository root:

```bash
c++ -std=c++20 -O3 verification/check_tripartite24.cpp -o /tmp/check-tripartite
/tmp/check-tripartite
```

Mathematical exploration, proof drafting, and formalization used AI assistance.
The theorem's scope is the statement in the Lean source; this is a research
note, not a peer-reviewed publication or an upstream submission.
