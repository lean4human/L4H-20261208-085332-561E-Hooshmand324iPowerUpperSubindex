# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Hooshmand’s Problem 3.24(i) on the upper subindex of nonnegative-base kth powers

## Original statement

    For a positive integer $k$, let $A(k)=\{m^k:m\in\mathbb{Z}_{\ge 0}\}$. Determine the upper subindex $|\mathbb{Z}:A(k)|^+$ for every $k\ge 1$. The formal target is the following calculation.
    
    $$
    |\mathbb{Z}:A(k)|^+ =
    \begin{cases}
    1 & k=1,\\
    2 & k=2,\\
    \aleph_0 & k\ge 3.
    \end{cases}
    $$

## Source or original work

    Mohammad Hadi Hooshmand, Subindices and subfactors of infinite groups and numbers, arXiv:2604.08724v1 (9 April 2026), DOI 10.48550/arXiv.2604.08724. arXiv:2604.08724v1, Section 3.1, p. 23, Problem 3.24(i), clause on the upper subindex of A(k).

## Definitions and assumptions

    The ambient group is $(\mathbb{Z},+)$. For $A,B\subseteq\mathbb{Z}$, a right subfactor $B$ relative to $A$ is an inclusion-maximal subset for which the map $(a,b)\mapsto a+b$ on $A\times B$ is injective. The upper subindex is the supremum of the cardinals $|B|$ over such subfactors. Commutativity identifies left and right subfactors, so both upper subindices have the same value.
