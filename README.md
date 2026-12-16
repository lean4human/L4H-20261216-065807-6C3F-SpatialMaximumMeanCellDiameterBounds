# Bounds on the largest mean diameter for plane arrangements in three dimensions

## Original statement

For $n\ge5$ let $P=(n-1)(n-2)(n-3)$. Then $3-6/(n-1)+6(\lfloor n/2\rfloor-2)/P\le\Delta(3,n)\le 3+4(2n^2-16n+21)/(3P)$.

## Source or original work

Antoine Deza and Feng Xie give the bounds in Proposition 6 of Hyperplane Arrangements with Large Average Diameter. The proof reference identifies a correction to the tetrahedron count.

## Definitions and assumptions

In real affine space take nonzero normals. Every choice of $d$ hyperplanes meets at a unique point and no $d+1$ meet. Count closures of bounded components of the complement. Cell diameter counts edges on a shortest path, maximized over pairs of vertices. Give all bounded cells equal weight. Maximize over all such arrangements with the given plane count and dimension.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Average diameter of a bounded cell of a simple arrangement

https://web.archive.org/web/20250119044246id_/http://www.openproblemgarden.org/op/average_diameter_of_a_bounded_cell_of_a_simple_arrangement

File SHA-256: 72553b489dae6bf60f4d195cde82d6c282901f572de1059341e166df2a0b92ea

Open Problem Garden, node 605, Discussion, three-dimensional bounds

$ 3-\frac{6}{n-1}+\frac{6(\lfloor\frac{n}{2}\rfloor-2)}{(n-1)(n-2)(n-3)}\leq \Delta_{{\mathcal A}}(3,n)\leq 3 + \frac{4(2n^2-16n+21)}{3(n-1)(n-2)(n-3)} $ for $ n\geq 5 $.
