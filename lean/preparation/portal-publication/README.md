# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    A product formula for a shifted binomial determinant with step three

## Original statement

    Prove or disprove that the following identity holds for every nonnegative integer $x$ and every positive integer $n$ with $n\ge x$.
    
    $$
    E_{0,x,-x,-3x}(n)=2\mu_1(x)\Xi(x)(-1)^{\lfloor x/3\rfloor}
    \prod_{i=1}^{n}
    \frac{2^{i-1}(4i-4)!}{(3i-3)!\bigl((i+1)/3\bigr)_{i-1}}.
    $$
    
    For integer shifts $\alpha,\beta,\gamma,\delta$, define the determinant over $\mathbb{Q}$ by
    
    $$
    E_{\alpha,\beta,\gamma,\delta}(n)
    =\det_{0\le i,j<n}\left(
    3^{i+\beta}\binom{i+3j+\gamma}{3j+\alpha}
    +\binom{-i+3j+\delta}{3j+\alpha}
    \right).
    $$
    
    For integers $a,k$, use the generalized binomial coefficient
    
    $$
    \binom{a}{k}=
    \begin{cases}
    \dfrac{\prod_{h=0}^{k-1}(a-h)}{k!},&k\ge0,\\
    0,&k<0.
    \end{cases}
    $$
    
    Define the two factors by
    
    $$
    \Xi(x)=\prod_{i=2}^{x}
    \frac{3(i-1)!(4i-4)!(4i-3)!}
    {2\bigl((3i-3)!\bigr)^2(3i-2)!},
    \qquad
    \mu_1(x)=
    \begin{cases}
    2,&3\mid(x-1),\\
    1,&\text{otherwise}.
    \end{cases}
    $$
    
    The rising factorial is $(b)_k=\prod_{h=0}^{k-1}(b+h)$ for $b\in\mathbb{Q}$ and $k\ge0$. Empty products equal $1$.

## Source or original work

    Christoph Koutschan, Christian Krattenthaler, Michael J. Schlosser. Determinant evaluations inspired by Di Francesco’s determinant for twenty-vertex configurations. arXiv preprint, version one, 16 January 2024. Page twenty-two, Section Seven, Conjecture Thirteen, first identity, Equation Seven dot Nineteen.

## Definitions and assumptions

    The dimension is taken to be positive. The paper’s shared quantifier states $n\ge x$, and its third identity in the same conjecture contains $1/n$. At $x=n=0$ the empty determinant is $1$ and the claimed right-hand side is $2$.
