# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Mathar’s conjecture on the maximum number of non-bonding dominoes on boards with one odd side

## Original statement

    On a rectangular grid of $r$ rows and $c$ columns, a domino covers two squares that share an edge. A placement is non-bonding if every square covered by one domino has Manhattan distance at least two from every square covered by any other domino. This permits corner contact and excludes overlap and edge contact.
    
    Let $D(r,c,d)$ count placements of exactly $d$ non-bonding dominoes. Distinct placements are counted separately even when related by a symmetry of the board. The maximum number of dominoes that can be placed is
    $$
    \bar d(r,c)=\max\{d\in\mathbb{Z}_{\ge 0}\mid D(r,c,d)>0\}.
    $$
    
    If one side length is a multiple of four and the other is an odd integer at least three, Mathar conjectures that
    $$
    \bar d(r,c)=\frac{rc}{4}.
    $$

## Source or original work

    Richard J. Mathar (2024). Bivariate Generating Functions Enumerating Non-Bonding Dominoes on Rectangular Boards. Section Three, page twelve, Conjecture Four.

## Definitions and assumptions

    The row and column counts satisfy $r,c\in\mathbb{Z}_{\ge 0}$. The side lengths obey
    $$
    (4\mid r\;\land\;c\equiv 1\pmod{2}\;\land\;c\ge 3)
    \;\lor\;
    (4\mid c\;\land\;r\equiv 1\pmod{2}\;\land\;r\ge 3).
    $$
