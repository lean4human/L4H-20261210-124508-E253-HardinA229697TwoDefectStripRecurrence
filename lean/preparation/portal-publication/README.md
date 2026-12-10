# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Hardin’s recurrence for four-row three-colour strips with two defects (OEIS A229697)

## Original statement

    For each positive integer $n$, let $a(n)$ count the $4\times n$ arrays with colours in $\{0,1,2\}$, exactly two defects on the specified bonds, and the row-major first-appearance rule below. Prove that the empirical recurrence in OEIS A229697 holds over $\mathbb{Z}$ for every integer $n\ge18$.
    
    $$
    \begin{aligned}
    a(n)={}&27a(n-1)-288a(n-2)+1557a(n-3)\\
    &-4644a(n-4)+8073a(n-5)-8343a(n-6)\\
    &+5022a(n-7)-1620a(n-8)+216a(n-9).
    \end{aligned}
    $$

## Source or original work

    R. H. Hardin, The On-Line Encyclopedia of Integer Sequences, A229697 (entry dated 27 September 2013). The empirical recurrence is in FORMULA. The array count and index convention are in NAME and OFFSET.

## Definitions and assumptions

    Index rows by $i=0,1,2,3$ and columns by $j=0,\ldots,n-1$. The bonds join $(i,j)$ to $(i,j+1)$ for $j+1<n$, and $(i,j+1)$ to $(i+1,j)$ for $i<3$ and $j+1<n$. These are all the bonds. Each bond with equal endpoint colours contributes one defect.
    
    Read the array row by row, from left to right within each row. A colour $b$ can appear in a cell only if every colour $c<b$ has already appeared in an earlier cell. Thus the colours that occur have first appearances ordered as $0,1,2$, stopping after the last colour used.
