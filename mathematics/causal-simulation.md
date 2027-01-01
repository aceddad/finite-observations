# One online simulator for every adaptive client

[Two-round example](causal-zh.md) · [Comparison bound](adaptive-comparison.md) · [Rational checks](../checks/causal.py)

A decision bound can sometimes do more than compare scores. Here the proof of the [adaptive comparison theorem](adaptive-comparison.md) extends to one online simulator for a whole family of users. We spell out the quantifiers because a family of simulators, one designed for each announced query schedule, is insufficient.

## 1. Task and result

Fix a finite set of hidden states and a finitely branching tree of queries. The laws $P_i^a,Q_i^a$ on each edge may depend on the query prefix. Given the state and the edge, each answer is freshly sampled from its prescribed law. The tree itself and both families of laws are known. Reports take values in standard Borel spaces.

An outside client chooses a query after seeing the previous **public** history. It may be randomized. A simulator must send this very query to $Q$, read the private $Q$ report and issue a simulated $P$ reply **before** seeing the next query. It may retain its previous private reports and random bits. It cannot see the true state, the client's private seed or future queries. There is one source call per target reply.

Let $\delta_{\mathrm{on}}(P\mid Q)$ be the infimum over these simulators of the supremum, over states and clients, of the total variation between the genuine and simulated public transcript laws. Total variation is the largest event probability difference. One simulator must serve all clients and states. Swapping the systems defines the opposite direction.

**Online comparison.** With the same $\rho,\tau$ as in the [one-step comparison](adaptive-comparison.md), computed over all available edges, both directions satisfy

```math
\delta_{\mathrm{on}}(P\mid Q)
\le \min\left(1,17M(\sqrt\rho+\tau^{1/3})\right).
```

Use suprema if there are infinitely many edges. The result covers finite trees, arbitrarily long play and a single simulator for all finite prefixes of an infinite, locally finite query tree. For general report spaces an arbitrarily small slack in the bound is allowed when choosing a simulator. We also allow identical edges $P^a=Q^a$ to be omitted from the parameter maxima as their one-step difference vanishes.

## 2. Experiments with an outside questioner

Begin with finite alphabets and a finite horizon. Consider the following decision problems. There is a prior on the hidden state. At every public history an outside questioner draws the next query from a specified distribution that may depend on the state and the public history. The acting agent sees this query and its fresh private observation, then chooses a public message. The message sets are finite. The terminal reward in $[0,1]$ depends on the state and the public transcript. The agent maximizes its expected reward. It knows the laws, but need not know the state.

The proof of the comparison theorem applies to this larger class with exactly the same constant. Here is the extra verification.

- At a message choice, take a maximum over the child continuation values. After smoothing, this dominates the smoothed value of each child. The weights themselves do not change.
- At a query announcement with state-dependent probabilities $k_i(a)$, the value is the sum of child values evaluated at $(w_i k_i(a))_i$. Smoothing commutes with this operation. For any pair the total outgoing square-root mass is $\sqrt{w_iw_j}\sum_a\sqrt{k_i(a)k_j(a)}\le\sqrt{w_iw_j}$. It cannot increase the available error budget.
- At a private response, apply the original comparison and affinity decrement. The information in this report remains available at every later decision. Dependence of the public message on earlier private observations causes no loss in the argument, since at a fixed public history the weights summarize all private information about the state relevant to future rewards.

Thus for every such game the optimal values with $P$ and $Q$ differ by at most the displayed bound. The same argument allows any additional common observations, as long as their conditional laws agree given the state and public history.

## 3. Why the simulator need not know its client

For finite systems there is an exact identity. The one-way online distance equals the supremum of the optimal $P$ reward minus the optimal $Q$ reward in the games of Section 2.

**From simulation to games.** In the $Q$ game run an online simulator and feed its public-style replies privately to an optimal $P$ agent. Only that agent's chosen messages go to the questioner. Conditional on the state, the agent and questioner jointly act as a client of the simulated reports. Fixing their random seeds reduces the comparison to a deterministic client and a bounded test on the transcript. Averaging cannot increase the error. The optimum in the $Q$ game is at least as good as this policy.

**From games to simulation.** A pure test consists of a state, a deterministic client and an acceptance event on the transcript. The tester's score is its acceptance probability with genuine $P$ minus the probability with the simulation. The sets of pure tests and pure online simulators are finite. A simulator can sample a complete contingent strategy before play. Finite minimax therefore permits the tester to choose a mixture of tests first, with the simulator then optimizing its expected simulated acceptance.

Fix such a mixture. It induces a prior on the state. At every public history and fixed state retain the types of tester whose previous queries agree with the transcript. Their conditional weights are their original weights renormalized on this set. Indeed, for any fixed acting policy the probability of producing all the recorded messages, including the integration over private reports, is the same for all compatible types at that state. Incompatible types give zero. This cancellation is why the hidden tester type does not enlarge the number of states in the bound. Use an arbitrary legal conditional law on empty branches.

The next query is drawn according to the compatible types. At a leaf the reward is the compatible average of the event indicators. This is a game of Section 2, with messages chosen from the target report alphabet. The best simulated acceptance equals the $Q$ optimum. Genuine acceptance is at most the $P$ optimum because the agent can pass through the genuine replies. This bounds the minimax difference by the largest game gap and proves the identity.

The same argument accommodates a private seed retained by the tester. For each state and realized seed the tester becomes a deterministic client and event. There is no requirement that the client announce a future policy to the simulator.

## 4. More than one horizon and general observations

With finite alphabets at each node, for every finite truncation the simulator exists by Section 3. A simulator can be written as behavior probabilities at its finite private histories, since it remembers its actions and observations. To convert a mixed contingent strategy, condition its initial seed on compatibility with its own previous choices in the history. The observation likelihood factors and any outside query probabilities are common to all compatible seeds. The resulting choice probabilities work for every state and client.

The product of these strategy simplexes is compact, or use a diagonal subsequence on the countable histories. At any fixed depth and for every deterministic client and event, the error constraints are closed because transcript probabilities are finite sums of products. The constraints for successive depths are nested by marginalization, so one simulator works at all depths. Terminal branches may be padded with null reports. For the infinite transcript the same bound holds by approximation of measurable events by cylinder events under the sum of the two transcript laws.

For general observations fix an arbitrary $\epsilon>0$. At each depth $t\ge1$ and each edge compress each experiment separately to a finite partition from which resampling within the selected cell reconstructs that law in total variation at most $\epsilon 2^{-t}$. As in [Section 5 of the comparison proof](adaptive-comparison.md), quantize the finitely many densities relative to their uniform mixture and resample using the mixture conditional on the cell. This construction uses no state information.

There are two details to check.

1. At each finite truncation compare games on the **finite** alphabets to the games using the original private responses. The public message alphabets stay finite. The original response can be binned without error. In the opposite direction resample the private observations and follow the original policy. Coupling until the first mismatch costs at most $\sum_t\epsilon 2^{-t}\le\epsilon$ in any bounded reward for either system. Thus the finite games have gap at most the claimed bound plus $2\epsilon$, without any need to show that the contrast parameters survive quantization. Section 3 and compactness now yield one online simulator for the finite partitions.
2. Bin the actual source observations, run that simulator and resample target outputs in their cells. A client reading resampled reports is a randomized client of the finite reports. More explicitly, pre-sample its random bits and all resampling seeds at finite histories. For each realization the queries and the event of interest are functions of the finite transcript, so the finite guarantee applies before averaging. The reconstructed genuine target differs from the original target by at most another $\epsilon$, also under adaptive queries. Pass to the full transcript by the cylinder argument.

This gives error at most the bound plus $3\epsilon$. Letting $\epsilon$ decrease proves the infimum statement. The argument is existential. It supplies neither a small computational cost nor an algorithm using an unknown instrument's raw observations without its laws.

## 5. Relation to earlier comparisons

For the classical equivalence between adapted processing of a scheduled signal stream and comparison in dynamic decision problems, see Greenshtein's result as stated in [de Oliveira, Theorem 5](https://henriquedeoliveiradotcom.wordpress.com/wp-content/uploads/2016/02/blackwells-informativeness-theorem-using-diagrams-v2.pdf#page=8). The static approximate comparison is the [Le Cam randomization criterion](https://arxiv.org/pdf/1605.03301#page=5). In this note the external questioner can select the input to the next channel after previous replies, and the simulator must honor that input. The proof includes the mixed-tester reduction and the error estimate in these conventions. We do not claim priority.

For a quantitative example distinguishing a fixed schedule from a single online strategy, see the [two-state calculation](causal-erasure.md). Neither this reduction nor the underlying comparison estimate has been checked in Lean.
