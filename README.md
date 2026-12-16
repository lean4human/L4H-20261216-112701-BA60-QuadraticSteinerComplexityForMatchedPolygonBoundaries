# Quadratic Steiner complexity for matched simple polygon boundaries

## Original statement

For two simple polygons with $n$ vertices each and a fixed boundary correspondence, at most $C n^2$ additional interior vertices per polygon suffice for compatible triangulations, for some absolute constant $C$. For arbitrarily large $n$ there are pairs for which every such triangulation needs at least $n^2/D$ added vertices per polygon for a fixed positive $D$.

## Source or original work

The Open Problems Project cites the polygon bounds of Boris Aronov, Raimund Seidel and Diane Souvaine.

## Definitions and assumptions

Boundary vertices with the same cyclic index correspond. The straight boundary cycle has no self intersections. A common list of triangular faces must cover each closed polygon with all added vertices strictly inside.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Compatible Triangulations

https://raw.githubusercontent.com/edemaine/topp/f351b28cdf824f3863ab526ae230303789cee27f/Problems/P.000038

File SHA-256: 6e40c705ae8840e359738a67f7010b9987e594b737b0a3529c6f3132671034b9

Problem 38, Partial and Related Results, fixed boundary polygons and quadratic Steiner complexity

For simple polygons with a fixed boundary correspondence,
$\Theta(n^2)$ Steiner points are always sufficient and sometimes
necessary~\cite{ass-ctsp-93}.
