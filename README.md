# A planar converse for weak saturation by four-cliques

## Original statement

The graph can be completed one missing edge at a time, each creating a new $K_4$, if and only if every planar placement in general position gives rank $2n-3$. General position requires affine independence on each set of at most three vertices.

## Source or original work

Dubin and Peled, arXiv 2612.01128v1, Theorem 1.5.

## Definitions and assumptions

Let $G$ be a simple graph on $n\ge3$ vertices with $2n-3$ edges. Assume the planar rigidity matrix has rank $2n-3$ whenever the placement coordinates are algebraically independent over $\mathbb Q$. Each edge row has opposite displacement vectors at its ends and zeros elsewhere.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

On the structure of minimally weakly saturated graphs for cliques

https://arxiv.org/pdf/2612.01128v1

File SHA-256: 51c21ee4707a66bd6eb135613aa00a86d2664fbfb0854def745dc75ebb2b794b

p. 4, Theorem 1.5

Theorem 1.5. Let G be a minimally 2-rigid graph. Then G is K4-weakly saturated if
and only if every general-position realization of G in R2 is infinitesimally rigid.
