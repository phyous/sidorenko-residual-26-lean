# A weighted count with residual constant 26

This package proves a bound on the cardinality of OpenAI's `NonDirectPairProfile` in Lean 4.34.1. It addresses the count requested in [Big O Speedrun verifier issue 442](https://github.com/bigospeedrun/verifier/issues/442) on the 28 allowed pairs of the [Sidorenko residual race](https://bigospeedrun.com/other/sidorenko).

## Statement

Let $K$ be a finite field of odd characteristic, $q=|K|$ and $E$ a symplectic space over $K$ of dimension $2D$. Write $\mathcal L$ for its Lagrangians. Among the 33 distinguished pairs take any profile $h$ with entries zero or two, supported on the 28 pairs with separation count one. Let $m$ count its nonzero entries. For $D\ge26$,

$$
|\mathrm{NonDirectPairProfile}(\omega,h)|\,
 q^{(2/3)\sum_e\binom{h_e+1}{2}}
\le 2^{28}65^{56}\,\mathrm{lagrangianConstant}(D)^{13}
 |\mathcal L|^{13} q^{-D+26}.
$$

The gain exponent on the left equals $2m$. Thus the unweighted exponent is $-D+26-2m$. The package also gives the unweighted exponent $-D+26$ for every natural $D$. This is a residual step only. It makes no claim about a dimension sufficient for the whole counterexample. It does not cover arbitrary profiles on all 33 pairs. The support restriction follows from vanishing separation excess by the included lemma `support_of_separationExcess_zero`.

All three statements count actual families in the types of [OpenAI's Spans.lean](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/Combinatorics/Sidorenko/Spans.lean). The original unweighted bound in that file uses 1575 and a different prefactor independent of $q$. Our proof uses a different exponent estimate from Petersen's $R\le28d$.

| Declaration in the namespace `SidorenkoSpansBridge` | Location | Content |
| --- | --- | --- |
| `weighted_bound_26` | [Result](Bridge/Result.lean) | Displayed theorem including the gain |
| `nondirectPairProfile_card_bound_26_with_gain` | [SpansBridge](Bridge/SpansBridge.lean) | Unweighted exponent $-D+26-2m$ for $D\ge26$ |
| `nondirectPairProfile_card_bound_26` | [Result](Bridge/Result.lean) | Unweighted exponent $-D+26$ for all $D$ |

## Build and inspect

Lean and Mathlib are pinned in [lean-toolchain](lean-toolchain) and [lakefile.toml](lakefile.toml). From the package root with elan installed, run

```sh
lake update
lake exe cache get
lake build Audit
lake env lean Audit.lean
```

[Audit.lean](Audit.lean) prints the types of the main results and axiom lists. The intended axiom set consists of `propext`, `Classical.choice` and `Quot.sound`. Local checking used direct Lean invocations on the modules in dependency order with the pinned Mathlib build and automatic implicit arguments disabled. No verification by the competition is implied.

## Why the estimate works

Two ordered basis slots are placed on each active pair, using the fixed order in [Graph](Sidorenko/Graph.lean). Before a slot, let $w$ be the global rank, $u,v$ the two incident ranks, and $\pi$ the intersection dimension of the incident spans. The slot is global if it raises the global rank. Otherwise it is quiet, single or double according as it raises zero, one or two incident ranks.

After including the cost of containment in Lagrangians, the net upper exponents for these four types are $\pi,\pi,u+v-D,w+u+v-2D$. There is a second option for a double. Its vector belongs to the orthogonal complement of the sum of both incident spans. This gives at most $q^{2D-u-v+\pi}$ choices, hence net cost $\pi$. We take this option for the final six disjoint pairs when $D\le m+20$, calling those pairs terminal.

Every $\pi$ can be charged to earlier slots. A global pays one on its own pair, a single pays through the endpoint where it raised rank, and a double pays through both endpoints. This follows from subtracting the global rank increments in the union of the two stars from the individual local increments. We use this estimate even on a defective step when taking the orthogonal-complement option. In fact the amortization may charge every step, since $\pi\ge0$.

The sum of a single's net exponent and outgoing charges is at most $22-D$. For a nonterminal double in the first 22 pairs it is at most $53-2D$. The checked order and degree inequality there is $2i+2\deg(a)+2\deg(b)\le54$ at zero-based pair index $i$. For a double in the final six pairs when $D>m+20$, the corresponding bound is $2m+21-2D$. A terminal double with the $\pi$ already paid can send at most two charges per later slot of the same pair. These inequalities are checked in [Order](Sidorenko/Order.lean) and [Charges](Sidorenko/Charges.lean).

Set aside an additional $\max(0,D-m-26)$ on every defect. At $D=26$ each nonterminal slot then needs at most one unit, and at larger $D$ each nonterminal pair needs at most one unit, from the possible global-to-own charge. A terminal pair needs at most two. This gives a budget of $2m$ at $D=26$, at most $m+6$ at $27\le D\le m+20$, and at most $m$ above that range. Nondirectness forces at least one defect. Subtracting the amount set aside leaves at most $2m-D+26$ in all cases. See [Bank](Sidorenko/Bank.lean) and [Transfer](Sidorenko/Transfer.lean).

[Setup](Bridge/Setup.lean) counts ordered bases, [Plans](Bridge/Plans.lean) bounds the choices along a trace, [Exponents](Bridge/Exponents.lean) proves the net costs and positive defect, and [SpansBridge](Bridge/SpansBridge.lean) injects the families with ordered bases into trace fibers. Each family has at least $q^{4m}/2^m$ basis choices and there are at most $65^{2m}$ traces. The resulting exponent after the center gain is $2m-D+26-4m+2m=-D+26$.

## Sources and credits

* [OpenAI's original preprint](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/A-counterexample-to-Sidorenkos-conjecture-September-23-2026/paper.pdf) and [Lean sources](https://github.com/openai/math/tree/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/Combinatorics/Sidorenko). The 16 included OAI files are unchanged.
* [Rohan Arun](https://github.com/rohanarun/sidorenko-template-refinements/tree/5ca68cb81cfcd7f1b32102b93e186b2b51d5e2f8) introduced the sequential type count. [Floration](https://github.com/floration/bigOspeedrunning/tree/981438ee549e4568d16d54d74dbd93ab057b8207/sidorenko) developed the reverse charge argument.
* [Max Petersen](https://github.com/mvp593/math/tree/3f309eba52c836952c365f53dd500d0b35ece628/sidorenko) formalized the sequential estimate at 28 and offset refinements. Rank, Reverse and Sequence are unchanged here. Graph is reordered, and Order and Charges adapt two of his arguments.
* [Priyam Awasthi](https://github.com/priyam-awasthi/sidorenko-spans-bridge/tree/c326ddc2c43c13a4cdb2691b86031a6d9533a29a) supplied the bridge design and much of the basis, trace, containment and counting code. That snapshot's README explicitly left the build unchecked. This package adapts and repairs the Lean proofs, including the family injection and rank calculations, and replaces the residual accounting.
* New work with OpenAI Codex includes the choice of ambient cap on a terminal matching, the revised order and simultaneous budget, and the checked transfer all the way through the weighted count.

Distributed under [Apache-2.0](LICENSE). See [NOTICE](NOTICE) for original notices.
