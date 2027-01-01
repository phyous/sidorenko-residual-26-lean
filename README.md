# A weighted count with residual constant 8

This package proves a bound on the cardinality of OpenAI's `NonDirectPairProfile` in Lean 4.34.1. It addresses the count requested in [Big O Speedrun verifier issue 442](https://github.com/bigospeedrun/verifier/issues/442) on the 28 allowed pairs of the [Sidorenko residual race](https://bigospeedrun.com/other/sidorenko).

## Statement

Let $K$ be a finite field of odd characteristic, $q=|K|$ and $E$ a symplectic space over $K$ of dimension $2D$. Write $\mathcal L$ for its Lagrangians. Among the 33 distinguished pairs take any profile $h$ with entries zero or two, supported on the 28 pairs with separation count one. Let $m$ count its nonzero entries. For $D\ge8$,

$$
|\mathrm{NonDirectPairProfile}(\omega,h)|\,
 q^{(2/3)\sum_e\binom{h_e+1}{2}}
\le 2^{28}65^{56}\,\mathrm{lagrangianConstant}(D)^{13}
 |\mathcal L|^{13} q^{-D+8}.
$$

The gain exponent on the left equals $2m$. Thus the unweighted exponent is $-D+8-2m$. The package also gives the unweighted exponent $-D+8$ for every natural $D$. This is a residual step only. It makes no claim about a dimension sufficient for the whole counterexample. It does not cover arbitrary profiles on all 33 pairs. The support restriction follows from vanishing separation excess by the included lemma `support_of_separationExcess_zero`.

All three statements count actual families in the types of [OpenAI's Spans.lean](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/Combinatorics/Sidorenko/Spans.lean). The original unweighted bound in that file uses 1575 and a different prefactor independent of $q$. Our proof uses a different exponent estimate from Petersen's $R\le28d$.

| Declaration in the namespace `SidorenkoSpansBridge` | Location | Content |
| --- | --- | --- |
| `weighted_bound_8` | [Result](Bridge/Result.lean) | Displayed theorem including the gain |
| `nondirectPairProfile_card_bound_8_with_gain` | [Result](Bridge/Result.lean) | Unweighted exponent $-D+8-2m$ for $D\ge8$ |
| `nondirectPairProfile_card_bound_8` | [Result](Bridge/Result.lean) | Unweighted exponent $-D+8$ for all $D$ |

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

This revision improves our previous residual constant 26 on exactly the same supported profiles. It has two independent counting arguments. Both have the displayed prefactor or smaller.

### Sparse support, $D\ge m+9$

Two ordered basis slots are placed consecutively on each active pair in the order of [Graph](Sidorenko/Graph.lean). Before a slot, let $w$ be the global rank, $u,v$ the two incident ranks, and $\pi$ the intersection dimension of the incident spans. The slot is global if it raises the global rank. Otherwise it is quiet, single or double according as it raises zero, one or two incident ranks.

After including containment in Lagrangians, the respective net upper exponents are $\pi,\pi,u+v-D,w+u+v-2D$. Every $\pi$ can be charged to earlier slots. A global pays one on its own pair, a single pays through the endpoint where it raised rank, and a double pays through both endpoints. This follows from subtracting the global rank increments in the union of the two stars from the individual local increments. It suffices to pay all the intersection charges, including those on single and double slots.

At a slot let $B$ count earlier incidences at either endpoint, with multiplicity. Let $H$ count later slots at a specified one of its endpoints, and $O$ count later slots on this same pair. [Order](Sidorenko/Order.lean) checks $B+H\le16$ and $B+O\le18$ for both choices of endpoint and all sublists. Only the other slot of the same pair can touch both endpoints. Hence the single cost including outgoing charges is at most $\min(16,2m)-D\le m+8-D$. For a double, bound $w$ by the number of earlier slots. The total is at most $2m-1+B+O-2D\le m+8-D$. This quantity is negative, and nondirectness forces at least one such defect. Global charges to the same pair total at most $m$. Thus [Charges](Sidorenko/Charges.lean), [Bank](Sidorenko/Bank.lean) and [Transfer](Sidorenko/Transfer.lean) bound the total by $2m-D+8$.

[Setup](Bridge/Setup.lean) counts ordered bases, [Plans](Bridge/Plans.lean) bounds the choices along a trace, [Exponents](Bridge/Exponents.lean) proves the net costs and positive defect, and [SpansBridge](Bridge/SpansBridge.lean) injects the families with ordered bases into trace fibers. Each family has at least $q^{4m}/2^m$ basis choices and there are at most $65^{2m}$ traces. The gain returns $2m$ powers, giving $-D+8$.

### Dense support, $8\le D\le m+8$

We can count even the direct families. For a surviving set of vertices with $a$ active edges we seek a saving of $2a+\min(a,D-8)$ powers relative to arbitrary labels. Keep the conditions that all surviving host edges have overlap at most two and active edges have overlap exactly two. [Peel](Bridge/Peel.lean) checks an elimination order with at most three later neighbors, the last two adjacent in a suitable listing if there are three.

Let $r=4$ for $D=8,9$ and $r=5$ above. If any two distinct remaining sites have overlap at least $j=r+1$, choose such an ordered pair and delete one endpoint. Conditional on the remaining labels this costs at most $2^j\mathrm{lagrangianConstant}(D)\, q^{-j(j+1)/2}$ by counting $j$-spaces in the other endpoint and applying containment, as shown in [Rare](Bridge/Rare.lean). Deletion loses at most six active edges. The 15 or 21 powers saved suffice to pay for this loss.

Otherwise delete the first surviving site in the checked order. Conditional on the others, suppose its $d$ active neighbors have labels $M_i$. Count pairs of vectors from each $M_i$ required to belong to the deleted label. Each valid label contributes $q^{4d}$ choices, allowing all ordered vectors including dependent ones. Expose these vectors block by block, with the adjacent pair of neighbors last if $d=3$.

For the span $U$ of exposed vectors, $s=\dim U$ and remaining list of labels $T$ with repetitions, use the exponent
$$
-Ds+\binom{s}{2}+\sum_{M\in T}\dim(U\cap M).
$$
At the empty list this is the containment estimate. For the next vector in $L$, put $a_0=\dim(U\cap L)$. Dependent choices cost $q^{a_0}$, canceled by removing this term. Ordinary fresh choices lie in $L\cap U^\perp$, of dimension $D-s+a_0$, canceled by the containment difference and removal of the term. Allow one power per block for a remaining slot of this same block.

If a fresh vector increases the intersection with a different future block $M$, it lies in $L\cap(U+M)$ of dimension at most $s+\dim(L\cap M)$. When $h$ slots outside the block remain, the extra exponent is at most
$$
2s+h+\dim(L\cap M)-D-a_0.
$$
There are at most four later slots outside the block. On the second vector, either the first was fresh and $a_0\ge1$, or the rank is already smaller. [Pairs](Bridge/Pairs.lean) checks that these exceptions need at most one extra power per block at $D=8$ and none above it. The resulting conditional estimate in [Star](Bridge/Star.lean) saves $2d$ powers at $D=8$ and $3d$ above, with factor $6^6\mathrm{lagrangianConstant}(D)$.

[GraphBound](Bridge/GraphBound.lean) combines the ordinary deletion and at most 169 ordered large-intersection events at each step. [Summation](Bridge/Summation.lean) absorbs $(170\cdot6^6)^{13}$ into $2^{28}65^{56}$. At the full set the saving is $2m+D-8$, as required before the gain.

## Sources and credits

* [OpenAI's original preprint](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/A-counterexample-to-Sidorenkos-conjecture-September-23-2026/paper.pdf) and [Lean sources](https://github.com/openai/math/tree/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/Combinatorics/Sidorenko). The 16 included OAI files are unchanged.
* [Rohan Arun](https://github.com/rohanarun/sidorenko-template-refinements/tree/5ca68cb81cfcd7f1b32102b93e186b2b51d5e2f8) introduced the sequential type count. [Floration](https://github.com/floration/bigOspeedrunning/tree/981438ee549e4568d16d54d74dbd93ab057b8207/sidorenko) developed the reverse charge argument.
* [Max Petersen](https://github.com/mvp593/math/tree/3f309eba52c836952c365f53dd500d0b35ece628/sidorenko) formalized the sequential estimate at 28 and offset refinements. Rank, Reverse and Sequence are unchanged here. Graph is reordered, and Order and Charges adapt two of his arguments.
* [Priyam Awasthi](https://github.com/priyam-awasthi/sidorenko-spans-bridge/tree/c326ddc2c43c13a4cdb2691b86031a6d9533a29a) supplied the bridge design and much of the basis, trace, containment and counting code. That snapshot's README explicitly left the build unchecked. This package adapts and repairs the Lean proofs, including the family injection and rank calculations, and replaces the residual accounting.
* New work with OpenAI Codex includes the sparse budget, a conditional moment for short lists of neighbors, the treatment of large intersections, and the checked transfer through both regimes to the weighted count.

Distributed under [Apache-2.0](LICENSE). See [NOTICE](NOTICE) for original notices.
