# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Fixed-Budget Component-Count Transfers on Trees and Bounded-Degree Graphs

## Original statement

    For every fixed integer $b\ge 2$, establish the following classification of transfers involving the component count.
    
    1. **Trees.** For each $\varepsilon>0$ there is a single tree with $n>b$ and all three target optima positive. For each of the directions $\mathrm{PC}\to\mathrm{NC}$, $\mathrm{LCC}\to\mathrm{NC}$, $\mathrm{NC}\to\mathrm{PC}$, and $\mathrm{NC}\to\mathrm{LCC}$, every exact source optimizer on that tree has transfer value below $\varepsilon$.
    2. **Transfers into the component count at bounded degree.** For every integer $\Delta\ge 3$, on every connected graph with $n>b$ and maximum degree at most $\Delta$ with $M_{\mathrm{NC}}(G,b)>0$, every exact PC optimizer and every exact LCC optimizer has transfer value into NC at least $1/[b(\Delta-1)]$.
    3. **Transfers out of the component count on subcubic trees.** For each $w\in\{\mathrm{PC},\mathrm{LCC}\}$, the infimum of $\tau^+_{\mathrm{NC}\to w}(G,b)$ over trees with $n>b$, maximum degree at most three, and $M_w(G,b)>0$ is zero. The domain for each target is nonempty.
    4. **Connected graphs of maximum degree at most two.** Every such graph with $n>b$ has an exact optimizer common to NC, PC, and LCC. For every ordered pair of these objectives, the optimistic transfer ratio is one whenever the selected target optimum is positive.

## Source or original work

    Onur Uğurlu, Objective Transfer in Single-Node Network Criticality: Optimal Constants and Exact Separation Thresholds, arXiv:2609.34394v1 (2026). Section 9, first paragraph, page 17, asks about vanishing directions involving the component count on restricted graph classes. Section 2, Definitions 1 and 2, specifies the scores and tie convention.

## Definitions and assumptions

    Let $G$ be a finite simple connected graph on $n$ vertices. Fix an integer budget $b$ with $2\le b<n$, and let $D\subseteq V(G)$ have $|D|=b$. Write $c_1,\ldots,c_m$ for the positive sizes of the components of the induced survivor graph $G-D$.
    
    Use the scores that count deleted vertices as lost.
    $$
    \operatorname{NC}(D)=m-1,\qquad
    \operatorname{PC}(D)=\binom n2-\sum_{i=1}^{m}\binom{c_i}{2},\qquad
    \operatorname{LCC}(D)=n-\max_i c_i.
    $$
    For an objective $w$, let $M_w(G,b)$ be its maximum over all deletions of exactly $b$ vertices. An exact $u$-optimizer is such a deletion attaining $M_u(G,b)$. Whenever $M_w(G,b)>0$, the transfer value of an exact $u$-optimizer $D$ is $w(D)/M_w(G,b)$. The optimistic ratio $\tau^+_{u\to w}(G,b)$ is the maximum of this value over all exact $u$-optimizers.
