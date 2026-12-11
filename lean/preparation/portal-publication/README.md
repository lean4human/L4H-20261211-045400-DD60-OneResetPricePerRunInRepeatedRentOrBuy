# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    One reset price per run in repeated rent-or-buy

## Original statement

    For every real reset price $K>0$, does there exist a single deterministic online rule $\pi_K$ such that every finite session $S$ with $P=P(S)\ge 3$ runs satisfies
    $$C_{r^{\pi_K}}(S)-C_{r^\star}(S)\le P K?$$
    Here $r^{\pi_K}$ is the schedule induced by the rule, and $r^\star$ is any minimum-cost schedule chosen with hindsight. The same rule must meet the bound for all eligible sessions and all their run counts.

## Source or original work

    Vasco Schiavo, A Sharp Additive Bound for the Threshold Rule in Repeated Rent-or-Buy, first arXiv version, November 2026. See the first of four open questions at the end of Section Five, subsection B, on PDF page fifteen. The model is given in Definitions Two through Four in Section Two, on PDF pages three and four.

## Definitions and assumptions

    A session has $T\ge 1$ calls and a schedule-independent sequence $(a_1,\ldots,a_{T-1})$ of nonnegative real increments. A run is a maximal contiguous block of equal increments. The empty sequence has zero runs. For a nonempty sequence the run count is
    $$P(S)=1+\#\{t\in\{2,\ldots,T-1\}:a_t\ne a_{t-1}\}.$$
    A schedule is $r=(r_1,\ldots,r_T)\in\{0,1\}^T$, where $r_t=1$ means reset at call $t$. The incoming history and total cost are
    $$h_1=0,\qquad h_{t+1}=(1-r_t)h_t+a_t\quad(1\le t<T),\qquad C_r(S)=\sum_{t=1}^T(h_t+r_t K).$$
    Each call pays the full incoming history, including on a reset or on the final call. After payment, the reset clears that history and the increment is appended if there is another call. The rule uses only the visible prefix $(a_1,\ldots,a_{t-1})$ to choose $r_t$, with the empty prefix at the first call. It can depend on $K$. It receives no advance information about the horizon or the runs.
