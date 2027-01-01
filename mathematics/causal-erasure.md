# Simulating an interactive experiment from a single erasure report

[中文例子](causal-zh.md) · [Uniform online comparison](causal-simulation.md) · [Check the four clients](../checks/causal.py)

Suppose a source privately reveals the true state $i$ with probability $1-r$ and otherwise returns a question mark. There is no further information. A client can query a target in several rounds. How well can a simulator using this source reproduce the target replies **before** knowing what the client will ask next?

All alphabets and the tree are finite in this note. The target may have memory. The client sees only the public transcript. Let $\delta$ be the least possible worst total variation error over states and adaptive clients, in the sense of the [online comparison](causal-simulation.md). Here the erasure report is available at the start.

## 1. Common mass with a deadline for each answer

A nonnegative flow $C$ assigns a mass to each public prefix $h$. For **each** possible query $a$ at the prefix it satisfies

```math
\sum_y C(h,a,y)=C(h).
```

The sum is over possible replies. Write $|C|$ for the root mass. A unit flow is precisely an online response rule, by dividing child masses by the parent mass on positive branches. Under a deterministic client the selected leaf masses sum to the root mass. Randomized clients cannot increase the maximum total variation because we can condition on their external random bits.

Let $P_i$ be the unit flow for the genuine target in state $i$. These numbers multiply only the conditional reply probabilities along the specified query path. The probability of choosing those queries is excluded. Define

```math
B(h)=
\begin{cases}
\min_i P_i(h),& h\ \mathrm{terminal},\\
\min_a\sum_y B(h,a,y),&\mathrm{otherwise}.
\end{cases}
```

Write $B$ for the root value. It has two interpretations.

1. It is the minimum, over deterministic clients, of the sum over their leaves of $\min_i P_i(h)$. This follows by backward induction since the client chooses at each history.
2. It is the greatest root mass of a flow dominated by every $P_i$. At the leaves this is immediate. At a prefix any common flow is bounded by each sum of child capacities. Conversely one may allocate any amount up to the minimum among the child capacities, separately for each query, and continue down the tree.

Consequently exact simulation is possible precisely if $r\le B$. On an erasure the simulator must use a common flow of mass $r$. When the state is revealed the residual $P_i-C$ is a nonnegative flow of mass $1-r$. Normalize on the chosen branch and omit zero-probability cases.

For one observation this reduces to the classical Doeblin coefficient and its erasure-channel characterization, recalled by [Makur and Singh, equation (1)](https://arxiv.org/pdf/2309.08475#page=1). The minimum over queries inside the recursion is what enforces the delivery deadlines.

## 2. Exact error, including more than two states

For a proposed common flow $C$ of mass $r$, let

```math
e_i(C)=\max_{\text{client }c}
   \sum_{h\ \mathrm{leaf\ of}\ c} (C(h)-P_i(h))_+ .
```

The maximum is over deterministic clients, computed by summing over replies and maximizing over queries from the leaves upwards. Then

```math
\delta=\min_{C\ge0,\ |C|=r\ \mathrm{flow}}\ \max_i e_i(C).
```

This is a finite linear program using upper variables for positive parts and maxima. Indeed the simulated law in state $i$ has the form $C+K_i$ with $K_i$ a nonnegative flow of mass $1-r$, so $e_i(C)$ is a lower bound.

For the other direction fix $i$. The signed flow $R=P_i-C$ has total mass $m=1-r$. It is possible to write $R=U-V$ with nonnegative flows $U,V$ of masses $m+e_i(C)$ and $e_i(C)$. At a terminal node start with the ordinary positive and negative parts. At each prefix choose the maximum over queries of the sum of the negative parts constructed for the children. For each query bring its sum up to this maximum by adding the same nonnegative extra flow to both parts below that query, for example along a deterministic reply rule. The difference remains unchanged. The positive sums now agree too, because the difference of the sums equals $R(h)$ for every query. This proves the decomposition and its mass by induction. Ordinary pointwise positive parts alone need not satisfy the flow equations.

Take $K_i$ to be the fraction of $U$ having mass $m$, or zero when $m=0$. The error $C+K_i-P_i=V-(U-K_i)$ is the difference of two nonnegative flows each of mass $e_i(C)$. It costs at most this amount for every client. This proves equality and gives the missing state-specific rules.

## 3. A closed formula for two states

With two states the minimum common mass is $B=1-\max_c\mathrm{TV}(P_0^c,P_1^c)$. The exact error simplifies to

```math
\boxed{\displaystyle \delta=\tfrac12(r-B)_+.}
```

The output pair of any simulator has total variation at most $1-r$ for every client. Apply the triangle inequality to a client attaining the maximum in the definition of $B$. For attainability when $r>B$, take a simultaneous common flow of mass $B$ and write the two normalized residuals as $L_0,L_1$. On an erasure, use the common flow with probability $B/r$ after normalizing it. Otherwise on that erasure choose a fair hidden guess and sample the corresponding residual. When the name is revealed use the correct residual. In state $i$ this changes mass $(r-B)/2$ from $L_i$ to the opposite residual. No future query is needed.

For more states the same guessing argument gives an upper bound $(1-1/M)(r-B)_+$. The linear program in Section 2 handles nonuniform residual similarity.

## 4. Two queries suffice to separate the quantifiers

Take $r=1/3$. Target reply one names the true bit with probability $3/4$. For the second query the client names one bit $a$. A hit occurs with probability $2/3$ if $i=a$ and never otherwise, with fresh randomness.

For a fixed second query, in the first-reply branch $y=a$ the two joint laws have common mass $1/4$. In the branch $y\ne a$ they have common mass $1/12$. Their sum is $1/3$, so each announced schedule admits an exact online simulation. This can be done by sampling a whole pair of replies from its common part or its state-specific residual, then sending them on time. The rule depends on the announcement.

If the client chooses $a=1-y$, both branches have common mass $1/12$. Now $B=1/6$ and the optimal single simulator has error $1/12$. Under equal priors this client can name the truth with probability $11/12$, whereas the source alone permits at most $5/6$. The [rational check](../checks/causal.py) enumerates all four deterministic clients and verifies an explicit online rule attaining the bound in both states.

An adaptive advantage for two classical channel calls has published precedents. See [Harrow, Hassidim, Leung and Watrous, Section 5](https://arxiv.org/pdf/0909.0256#page=7) for examples with a common menu of inputs. Here the first report is prescribed and the second question is selected from a different menu. The calculation concerns a directional online simulation error. The [subsequent two-query curve](two-queries.md) proves that $1/12$ is sharp for this erasure probability among two-stage experiments with a fixed first signal, fresh follow-ups and exact simulation of every fixed schedule.
