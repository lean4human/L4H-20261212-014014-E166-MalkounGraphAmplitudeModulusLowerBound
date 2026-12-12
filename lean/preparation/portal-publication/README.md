# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Malkoun’s uniform lower-bound conjecture for graph amplitude moduli

## Original statement

    For every finite undirected simple graph $G=(V,E)$, let $A_G$ be its graph amplitude, defined below on $C_G(\mathbb R^3)$. Define
    $$
    c_G=\inf\{\,|A_G(x)|:x\in C_G(\mathbb R^3)\,\}.
    $$
    Malkoun’s Conjecture B asserts that $c_G\ge 1$ for every such graph.

## Source or original work

    Joseph Malkoun, Finite graphs and configurations of points, arXiv preprint, third version, 2026. Page eight, Section Three, Conjecture B immediately after Definition Three dot One and Equation Twenty-One.

## Definitions and assumptions

    The vertices of an edge must occupy distinct points. Thus the configuration space is
    $$
    C_G(\mathbb R^3)=\{\,x:V\to\mathbb R^3:x(v)\ne x(w)\text{ whenever }\{v,w\}\in E\,\}.
    $$
    
    Write $S_G=\{\,(v,w):\{v,w\}\in E\,\}$ for the ordered edges and $\operatorname{rev}(v,w)=(w,v)$ for reversal. For each ordered edge $e=(v,w)$, put $d=(d_1,d_2,d_3)=x(w)-x(v)$ and choose a unit vector $\psi_e\in\mathbb C^2$ satisfying
    $$
    \begin{pmatrix} d_3&d_1-\mathrm i d_2\\ d_1+\mathrm i d_2&-d_3\end{pmatrix}
    \psi_e=\|d\|_2\psi_e.
    $$
    
    Choose an orientation $\Delta$ by taking one ordered edge from each reversal pair. Let $P_G$ be the group of permutations of $S_G$ that preserve the first vertex of every ordered edge. With $\omega(u,v)=u_1v_2-u_2v_1$, the graph amplitude is
    $$
    A_G(x)=
    \frac{\displaystyle\sum_{\sigma\in P_G}
     \prod_{e\in\Delta}
     \omega\bigl(\psi_{\sigma(e)},\psi_{\sigma(\operatorname{rev}(e))}\bigr)}
    {\displaystyle\prod_{e\in\Delta}
     \omega\bigl(\psi_e,\psi_{\operatorname{rev}(e)}\bigr)}.
    $$
    The spinors for opposite directions are orthogonal and the denominator is nonzero. The ratio is independent of the orientation and of the phases of the chosen spinors. Empty products are one.
