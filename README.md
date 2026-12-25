# Rounding the Bidirected Cut Relaxation for Steiner Forest Below Two

Lean 4 formalization accompanying the manuscript by Morteza Alimi,
Jarosław Byrka and Krzysztof Łukasiewicz, dated 25 December 2026.

## The main statements

The input consists of a finite undirected graph, a finite list of demand
pairs, nonnegative costs and a feasible Forest-BCR point of cost B.
Theorem 1 gives a forest connecting every pair at cost at most
**(2 − 1/115000) B**. For rational costs and a rational point, one
deterministic polynomial-time machine achieves this guarantee for all
input sizes. Both proofs establish the sharper factor **2 − 1/114847**
before weakening it to the stated constant.

For a quick review, start with the first two statements in
[Statements.txt](Statements.txt). The names in the table have prefix
`ForestBCR.` and the source files are under `ForestBCR/`.

| Claim | File | Declaration |
| --- | --- | --- |
| Theorem 1, real inputs | [Gap.lean](ForestBCR/Gap.lean) | `forest_bcr` |
| Theorem 1, rational inputs and time bound | [GeneralBit.lean](ForestBCR/GeneralBit.lean) | `Poly.forest_bcr_polynomial` |
| Stronger real bound with arbitrary root labels | [Gap.lean](ForestBCR/Gap.lean) | `Network.Valid.sharp` |
| Stronger bound for the same machine | [GeneralBit.lean](ForestBCR/GeneralBit.lean) | `Poly.roundForest_time`, `Poly.roundForest_sharp` |
| Minimum forest cost and LP optimum | [Optimum.lean](ForestBCR/Optimum.lean) | `Network.integrality_gap` |
| Supremum of ratios for positive LP optimum | [GapSupremum.lean](ForestBCR/GapSupremum.lean) | `forest_bcr_gap` |
| Theorem 5 for the actual rational trials | [BitStability.lean](ForestBCR/BitStability.lean) | `Poly.trial_stability` |
| Bounds on a real growth history | [PruningStability.lean](ForestBCR/PruningStability.lean) | `Network.History.stability` |

The feasible point is **supplied**. No optimality assumption is needed
for rounding. The proof of attainment of the LP optimum over the reals
is separate. The package does not implement polynomial-time optimization
of an arbitrary LP or extract an executable solver.

## Reproducing the checks

Use the Lean version in `lean-toolchain` with elan. In the directory
containing this README run

```sh
lake exe cache get
bash verify.sh
lake env lean --run Replay.lean
```

The first command obtains cached mathlib builds and is optional if the
dependencies are already built. The Git revisions are pinned in
`lake-manifest.json`. The runtime proofs use cslib-frontier. No manuscript
files or other research projects are required for the build.

* `ForestBCR.lean` directly imports every project module. `verify.sh`
  builds that aggregate and runs `Audit.lean`. The audit checks the
  transitive axiom dependencies of every safe, nonpartial declaration
  from those modules. It rejects local axioms and any dependency beyond
  `propext`, `Classical.choice` and `Quot.sound`. It also prints selected
  definitions and statements, including the precise hypotheses.
* `Replay.lean` imports the external dependencies into a fresh environment,
  checks that it contains no project modules, and replays all the audited
  declarations through Lean's kernel. It checks that every declaration is
  present afterwards. This uses the same kernel as the build.
* [Verification.txt](Verification.txt) records the tests performed on this
  snapshot. [Manuscript.sha256](Manuscript.sha256) identifies the TeX and
  bibliography files used for comparison. These hashes identify a specific
  source snapshot, so subsequent editorial changes can change them.

## Model and introductory arguments

[Model.lean](ForestBCR/Model.lean) defines the graph, the point and the LP
cuts. A demand meets a shore if at least one endpoint belongs to it, even
when both do. The cut constraint applies whenever that shore misses the
root. Different edge labels allow parallel edges. Repetitions in the
demand list and zero costs are allowed.

* `Network.feasible_iff` equates feasibility with a path for every pair.
  `Network.forest_iff` in `Orientation` shows that the private-cut test for
  every chosen edge is equivalent to the absence of an alternative path
  between its ends. `Network.feasible.integral` orients a subset of a
  feasible edge set and produces a binary point of no greater cost.
* `Network.tests_iff` in `FlowTests` proves equivalence to separate
  flows to the root for each demand, endpoint and row. Each test can
  use the full arc capacities. `Network.Valid.project` sums both directions
  across rows. `Cap` and `Optimum` give a compactness proof of attainment.
  `one_mem_forestRatios` uses a single edge of cost one and one demand to
  witness a positive LP optimum and a ratio of one.
* In §1.1, `Network.compare_optima` in `Comparison` exhibits minimizers
  with `U* ≤ B* ≤ OPT`. `Network.Valid.star_bound` in `StarBound` counts
  distinct leaves of a common endpoint. `Network.star_example` in
  `StarExample` proves `U* = n/2` and `B* = OPT = n − 1` for the complete
  unit-cost example. Here the undirected witness spreads weight over
  ordered vertex pairs. The paper uses a Hamiltonian cycle.
* `Network.Representatives.toForestBCR` in `Representative` reverses
  outward arcs and copies the assignment of the demand component to
  each demand. Read the fields of `Network.Representatives` for the
  hypotheses on the input rows, including the total paid edge capacity.
  The implication from those inequalities is checked. Identification of
  the inequalities with the cited external formulation is a reading of
  that source.
* In §1.2, `Network.Valid.share_identities`, `shared_cut` and `third_part`
  in `SharedCut` prove the total-variation identities, the lower bound on
  a shared cut, and the extra unit obtained by combining its excess with
  the load beyond two parts in a phase.

## Rounding proof

| Sections | Main files and intermediate facts |
| --- | --- |
| 2 | `Growth`, `Timed`, `Routing`, `Levels`, `Priority`, `Accounting`, `Owners` and `Distance` give the common history, cut accounting and path lists. |
| 3 | `Numerics` verifies the inequalities and coefficient table, including the logarithmic estimates. `Reduction`, `Main` and `Gap` assemble the existence proof. |
| 4–6 | `Pruning.Run.root_estimate`, `Pruning.Run.width_of_purchases` and `Ext.exterior` bound the local purchases, the third endpoint and the exterior flow. |
| 7 | `PruningDelete`, `Rays` and `Records` handle deletion, the remaining load and supplemental paths. `PriceTree`, `RayTree`, `Trace` and `RayTrace` record positions on the tree of prices. |
| 8 | `Pruning.Run.Previous.pair_exists` constructs both scans. `Pruning.Run.Register.restore_all` proves the aggregate restoration inequality. |
| 9 | `Contacts`, `Kept`, `Outcomes` and `PortRoutes` construct groups. `RayEstimate` and `Pruning.Run.duration_bound` in `Endgame` give the duration bound. |
| 10 | `Pruning.Run.isolated` in `Purchases` gives the isolated-pair completion bound. |
| 11 | `PolyBinary`, `GeneralBit`, `BitCandidates` and `BitStability` connect the estimates to the binary machine and its actual outputs. |

The real existence proof handles zero-duration growth events directly.
It can minimize over all finite purchases via `Network.History.search`.
For nonempty demand types, `Network.History.stability` supplies both
forests and the three inequalities on a given growth history. This
argument avoids the limiting step through rational inputs in §3.

The algorithmic proof uses the six specified timed completions, including
the one with no purchases, and the isolated-pair completion. If the empty
forest is feasible the algorithm exits immediately. Otherwise
`Poly.trial_stability` proves that loc is the minimum of the six actual
costs, pair is the other candidate cost, both candidates are feasible
forests and the output costs min(loc, pair). For the same computed
history, with s = 2B − loc, it proves

* Z ≤ 15951 s,
* B − M ≤ 15953 s,
* pair ≤ B + 114846 s.

The statement about the six computed trials concerns rational inputs.
The real-history theorem uses a different search. These are distinct
claims with separate proofs.

## Machine model

`Poly.BitTime` quantifies a finite-state deterministic multitape Turing
machine and a common polynomial time and space bound before quantifying
the encoded requests. The alphabets are binary. A request encodes the
graph, demands, costs, capacities and shares. The output encodes a Boolean
edge mask decoded by `Poly.edges`. Time and space are bounded on every
encoded request, even with inconsistent dimensions. The approximation
claim uses nonnegative costs and a valid point. Arbitrary strings outside
the request encoding have no specified meaning.

`Flow.builder_time` and `Flow.paths` construct weighted lists of simple
paths using a verified cost-scaling circulation algorithm. `RangeSetup`
computes a rational subdivision from the history and path decomposition.
`AtlasProof`, `AtlasAxis` and `RangeChoice` produce a finite list of
offset choices. Midpoints determine combinatorial choices and endpoints
supply limiting contacts. `RangeMenu` proves a time bound for constructing
the trials. `RangeWitness` proves the list contains a suitable entry.
`BitRank`, `RangeTrial` and `RangeCover` justify scoring actual gains.
The analytical optimizer is never an input to the machine.

Some intermediate estimates have explicit hypotheses about subroutines
or the remaining load. The final function `Poly.roundForest` fixes all
subroutines and the main theorems impose no such hypotheses. The machine
proof establishes the existence of a machine computing this function.
No transition table is extracted.

The formalization checks mathematical statements, including the main
bounds above. It does not certify every line of the exposition, all
illustrative examples, bibliographic claims, or the proofs in cited works.

## Citation and licence

For the mathematical results, cite the accompanying paper. For the Lean
formalization, cite the specific version you used. The software citation
is in [CITATION.cff](CITATION.cff).

The source code of this project is distributed under the
[Apache License, Version 2.0](LICENSE).
