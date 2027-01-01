/- Copyright (c) 2026. Apache-2.0; see LICENSE and NOTICE. -/
/- Modified January 1, 2027 from Priyam Awasthi's SpansBridge.lean
(c326ddc2c43c13a4cdb2691b86031a6d9533a29a), Apache-2.0. See NOTICE.
Replaced residual accounting and added the ambient cap on terminal steps. -/
import Bridge.Setup
import Sidorenko.Transfer
namespace SidorenkoSpansBridge

open Module Submodule
open scoped BigOperators
open OAI.SidorenkoCounterexample

def mkPlan : List Sidorenko.Pair → List StepSig → List (Sidorenko.Pair × StepSig)
  | e :: es, s :: ss => (e, s) :: mkPlan es ss
  | _, _ => []

theorem mkPlan_map_fst (es : List Sidorenko.Pair) (ss : List StepSig)
    (hlen : ss.length = es.length) :
    (mkPlan es ss).map Prod.fst = es := by
  induction es generalizing ss with
  | nil => rfl
  | cons e es ih =>
    cases ss with
    | nil => cases hlen
    | cons s ss =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp [mkPlan, ih ss hlen]

def planGlobalDim : List (Sidorenko.Pair × StepSig) → ℕ
  | [] => 0
  | (_, sig) :: rest => planGlobalDim rest + sig.1.g

def planLocalDim (a : Fin 13) : List (Sidorenko.Pair × StepSig) → ℕ
  | [] => 0
  | (e, sig) :: rest =>
      planLocalDim a rest +
        (if a = e.1 then sig.1.l₁ else 0) +
        (if a = e.2 then sig.1.l₂ else 0)

def planResidualSum (D m : ℕ) : List (Sidorenko.Pair × StepSig) → ℤ
  | [] => 0
  | (e, sig) :: rest =>
      let w : ℤ := planGlobalDim rest
      let v₁ : ℤ := planLocalDim e.1 rest
      let v₂ : ℤ := planLocalDim e.2 rest
      let pi : ℤ := sig.2.val
      (match sig.1 with
        | .global | .quiet => pi
        | .left   | .right => v₁ + v₂ - D
        | .both => if Sidorenko.terminal D m e then pi else w + v₁ + v₂ - 2 * D) +
        planResidualSum D m rest

def stepChoiceExp (D m : ℕ) (e : Sidorenko.Pair) (sig : StepSig)
    (rest : List (Sidorenko.Pair × StepSig)) : ℕ :=
  let w := planGlobalDim rest
  let v₁ := planLocalDim e.1 rest
  let v₂ := planLocalDim e.2 rest
  let pi := sig.2.val
  match sig.1 with
  | .global => 2 * D - (v₁ + v₂ - pi)
  | .quiet  => pi
  | .left   => v₂
  | .right  => v₁
  | .both   => if Sidorenko.terminal D m e then 2 * D - (v₁ + v₂ - pi) else w

def planChoiceExp (D m : ℕ) : List (Sidorenko.Pair × StepSig) → ℕ
  | [] => 0
  | (e, sig) :: rest => stepChoiceExp D m e sig rest + planChoiceExp D m rest

section PlanMatching
variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]
variable (ω : LinearMap.BilinForm K E)

/-- Reversed-chronological entry list `xs` matches `plan` if every entry satisfies
symplectic orthogonality to the earlier endpoint spans and realizes the prescribed `(kind, pi)`. -/
def MatchesPlan :
    List (Sidorenko.Pair × StepSig) → List (Sidorenko.Entry E) → Prop
  | [], [] => True
  | (e, sig) :: rest, (e', x) :: xs =>
      e' = e ∧
      MatchesPlan rest xs ∧
      x ∈ ω.orthogonal
        (Sidorenko.spanPrefix K (Sidorenko.touches e.1) xs ⊔
         Sidorenko.spanPrefix K (Sidorenko.touches e.2) xs) ∧
      (Sidorenko.typeOf K xs e x).classify = sig.1 ∧
      finrank K ↥(Sidorenko.spanPrefix K (Sidorenko.touches e.1) xs ⊓
        Sidorenko.spanPrefix K (Sidorenko.touches e.2) xs : Submodule K E) = sig.2.val
  | _, _ => False

theorem matchesPlan_map_fst {plan : List (Sidorenko.Pair × StepSig)}
    {xs : List (Sidorenko.Entry E)} (hm : MatchesPlan ω plan xs) :
    xs.map Prod.fst = plan.map Prod.fst := by
  induction plan generalizing xs with
  | nil =>
    cases xs with
    | nil => rfl
    | cons _ _ => exact False.elim hm
  | cons p rest ih =>
    cases xs with
    | nil => exact False.elim hm
    | cons ex xs =>
      obtain ⟨heq, hrest, _, _, _⟩ := hm
      simp [heq, ih hrest]

theorem matchesPlan_globalDim {plan : List (Sidorenko.Pair × StepSig)}
    {xs : List (Sidorenko.Entry E)} (hm : MatchesPlan ω plan xs) :
    finrank K (Sidorenko.spanPrefix K Sidorenko.allPairs xs) = planGlobalDim plan := by
  induction plan generalizing xs with
  | nil =>
    cases xs with
    | nil => exact finrank_bot K E
    | cons _ _ => exact False.elim hm
  | cons p rest ih =>
    obtain ⟨e, sig⟩ := p
    cases xs with
    | nil => exact False.elim hm
    | cons ex xs =>
      obtain ⟨heq, hrest, _, hkind, _⟩ := hm
      have hbits := Sidorenko.typeOf_bits (K := K) xs e ex.2
      have hg : sig.1.g = Sidorenko.indicator (Sidorenko.spanPrefix K Sidorenko.allPairs xs) ex.2 := by
        rw [← hkind]; exact hbits.1
      change finrank K ↥((K ∙ ex.2) ⊔ Sidorenko.spanPrefix K Sidorenko.allPairs xs : Submodule K E) =
        planGlobalDim rest + sig.1.g
      rw [Sidorenko.finrank_insert, ih hrest, hg]

theorem matchesPlan_localDim {plan : List (Sidorenko.Pair × StepSig)}
    {xs : List (Sidorenko.Entry E)} (hm : MatchesPlan ω plan xs)
    (hsort : ∀ p ∈ plan, p.1.1 < p.1.2) (a : Fin 13) :
    finrank K (Sidorenko.spanPrefix K (Sidorenko.touches a) xs) = planLocalDim a plan := by
  induction plan generalizing xs with
  | nil =>
    cases xs with
    | nil => exact finrank_bot K E
    | cons _ _ => exact False.elim hm
  | cons p rest ih =>
    obtain ⟨e, sig⟩ := p
    cases xs with
    | nil => exact False.elim hm
    | cons ex xs =>
      obtain ⟨heq, hrest, _, hkind, _⟩ := hm
      have hne : e.1 ≠ e.2 := ne_of_lt (hsort (e, sig) List.mem_cons_self)
      have hih := ih hrest (fun q hq => hsort q (List.mem_cons_of_mem _ hq))
      have hbits := Sidorenko.typeOf_bits (K := K) xs e ex.2
      have hl1 : sig.1.l₁ =
          Sidorenko.indicator (Sidorenko.spanPrefix K (Sidorenko.touches e.1) xs) ex.2 := by
        rw [← hkind]; exact hbits.2.1
      have hl2 : sig.1.l₂ =
          Sidorenko.indicator (Sidorenko.spanPrefix K (Sidorenko.touches e.2) xs) ex.2 := by
        rw [← hkind]; exact hbits.2.2
      simp only [planLocalDim]
      rcases ex with ⟨e', x⟩; dsimp only at heq hbits hl1 hl2 ⊢; subst heq
      by_cases h1 : a = e'.1
      · have h2 : a ≠ e'.2 := h1 ▸ hne
        have ht : Sidorenko.touches a e' = true := by simp [Sidorenko.touches, h1]
        rw [Sidorenko.spanPrefix, ite_eq_left ht, ite_eq_left h1, ite_eq_right h2, Nat.add_zero,
          Sidorenko.finrank_insert, hih, hl1, ← h1]
      · by_cases h2 : a = e'.2
        · have ht : Sidorenko.touches a e' = true := by simp [Sidorenko.touches, h2]
          rw [Sidorenko.spanPrefix, ite_eq_left ht, ite_eq_right h1, ite_eq_left h2, Nat.add_zero,
            Sidorenko.finrank_insert, hih, hl2, ← h2]
        · have ht : Sidorenko.touches a e' = false := by simp [Sidorenko.touches, h1, h2]
          rw [Sidorenko.spanPrefix, ite_eq_right (by simp [ht]), ite_eq_right h1, ite_eq_right h2,
            Nat.add_zero, hih]

theorem matchesPlan_residualSum (D m : ℕ) {plan : List (Sidorenko.Pair × StepSig)}
    {xs : List (Sidorenko.Entry E)} (hm : MatchesPlan ω plan xs)
    (hsort : ∀ p ∈ plan, p.1.1 < p.1.2) :
    ((Sidorenko.termsAfter K [] xs).map (Sidorenko.fee D m)).sum = planResidualSum D m plan := by
  induction plan generalizing xs with
  | nil =>
    cases xs with
    | nil => rfl
    | cons _ _ => exact False.elim hm
  | cons p rest ih =>
    obtain ⟨e, sig⟩ := p
    cases xs with
    | nil => exact False.elim hm
    | cons ex xs =>
      obtain ⟨heq, hrest, _, hkind, hpi⟩ := hm
      rcases ex with ⟨e', x⟩; dsimp only at heq hkind hpi ⊢; subst e'
      have hsr : ∀ q ∈ rest, q.1.1 < q.1.2 := fun q hq => hsort q (List.mem_cons_of_mem _ hq)
      have hw := matchesPlan_globalDim ω hrest
      have hv1 := matchesPlan_localDim ω hrest hsr e.1
      have hv2 := matchesPlan_localDim ω hrest hsr e.2
      simp only [Sidorenko.termsAfter, List.append_nil, List.map_cons, List.sum_cons,
        planResidualSum]
      rw [ih hrest hsr]
      cases hk : sig.1 <;>
        simp [Sidorenko.fee, Sidorenko.raw, Sidorenko.termOf, hkind, hk, hw, hv1, hv2, hpi] <;>
          split <;> simp

theorem matchesPlan_finite [Finite E] (plan : List (Sidorenko.Pair × StepSig)) :
    Finite {xs : List (Sidorenko.Entry E) // MatchesPlan ω plan xs} := by
  induction plan with
  | nil =>
    refine Finite.of_injective (fun _ => ()) ?_
    intro ⟨a, ha⟩ ⟨b, hb⟩ _
    cases a with
    | nil =>
      cases b with
      | nil => rfl
      | cons _ _ => exact False.elim hb
    | cons _ _ => exact False.elim ha
  | cons p rest ih =>
    obtain ⟨e, sig⟩ := p
    haveI : Finite {xs : List (Sidorenko.Entry E) // MatchesPlan ω rest xs} := ih
    let f : {xs : List (Sidorenko.Entry E) // MatchesPlan ω ((e, sig) :: rest) xs} →
        E × {xs : List (Sidorenko.Entry E) // MatchesPlan ω rest xs} := fun x =>
      match x with
      | ⟨(e', v) :: xs, h⟩ => (v, ⟨xs, h.2.1⟩)
      | ⟨[], h⟩ => False.elim h
    refine Finite.of_injective f ?_
    intro ⟨a, ha⟩ ⟨b, hb⟩ hfeq
    cases a with
    | nil => exact False.elim ha
    | cons ea a' =>
      cases b with
      | nil => exact False.elim hb
      | cons eb b' =>
        simp only [f, Prod.mk.injEq, Subtype.mk.injEq] at hfeq
        have h1 : ea.1 = e := ha.1
        have h2 : eb.1 = e := hb.1
        have hea : ea = eb := Prod.ext (h1.trans h2.symm) hfeq.1
        exact Subtype.ext (by dsimp only; rw [hea, hfeq.2])

/-- Single-step cardinality bound for one vector matching `(e, sig)` above `xs`. -/
theorem step_card_le [Fintype K] [Finite E] (hω : ω.Nondegenerate)
    (D m : ℕ) (hD : 2 * D = finrank K E)
    (e : Sidorenko.Pair) (sig : StepSig) (rest : List (Sidorenko.Pair × StepSig))
    (hsort : ∀ p ∈ rest, p.1.1 < p.1.2)
    (xs : List (Sidorenko.Entry E)) (hxs : MatchesPlan ω rest xs) :
    Nat.card {x : E //
      x ∈ ω.orthogonal
        (Sidorenko.spanPrefix K (Sidorenko.touches e.1) xs ⊔
         Sidorenko.spanPrefix K (Sidorenko.touches e.2) xs) ∧
      (Sidorenko.typeOf K xs e x).classify = sig.1 ∧
      finrank K ↥(Sidorenko.spanPrefix K (Sidorenko.touches e.1) xs ⊓
        Sidorenko.spanPrefix K (Sidorenko.touches e.2) xs : Submodule K E) = sig.2.val} ≤
      Fintype.card K ^ stepChoiceExp D m e sig rest := by
  let A := Sidorenko.spanPrefix K (Sidorenko.touches e.1) xs
  let B := Sidorenko.spanPrefix K (Sidorenko.touches e.2) xs
  let G := Sidorenko.spanPrefix K Sidorenko.allPairs xs
  have hw : finrank K G = planGlobalDim rest := matchesPlan_globalDim ω hxs
  have hv1 : finrank K A = planLocalDim e.1 rest := matchesPlan_localDim ω hxs hsort e.1
  have hv2 : finrank K B = planLocalDim e.2 rest := matchesPlan_localDim ω hxs hsort e.2
  let P (x : E) : Prop :=
    x ∈ ω.orthogonal (A ⊔ B) ∧
    (Sidorenko.typeOf K xs e x).classify = sig.1 ∧
    finrank K ↥(A ⊓ B : Submodule K E) = sig.2.val
  have hbound_sub (S : Submodule K E) (n : ℕ) (hn : finrank K S = n)
      (hmem : ∀ x : E, P x → x ∈ S) :
      Nat.card {x : E // P x} ≤ Fintype.card K ^ n := by
    have hinj := Nat.card_le_card_of_injective
      (fun x : {x : E // P x} => (⟨x.val, hmem x.val x.property⟩ : S))
      (fun a b h => Subtype.ext (by simpa using congrArg Subtype.val h))
    rw [natCard_submodule_eq_pow S, hn] at hinj
    exact hinj
  change Nat.card {x : E // P x} ≤ Fintype.card K ^ stepChoiceExp D m e sig rest
  by_cases hex : Nonempty {x : E // P x}
  · obtain ⟨⟨_x₀, _, _, hpi⟩⟩ := hex
    have hamb : Nat.card {x : E // P x} ≤
        Fintype.card K ^ (2 * D - (planLocalDim e.1 rest + planLocalDim e.2 rest - sig.2.val)) := by
      refine hbound_sub (ω.orthogonal (A ⊔ B)) _ ?_ (fun x hx => hx.1)
      have hpi_le : sig.2.val ≤ planLocalDim e.1 rest := by
        rw [← hpi, ← hv1]; exact Submodule.finrank_mono inf_le_left
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq A B
      rw [hv1, hv2, hpi] at hsup
      rw [ω.finrank_orthogonal hω (A ⊔ B), ← hD]
      omega
    cases hk : sig.1 with
    | global => simpa only [stepChoiceExp,hk] using hamb
    | quiet =>
      refine hbound_sub (A ⊓ B) _ (by simpa [stepChoiceExp, hk] using hpi) ?_
      intro x hx
      have hbits := Sidorenko.typeOf_bits (K := K) xs e x
      dsimp only at hbits
      rw [hx.2.1, hk] at hbits
      have hi1 : Sidorenko.indicator A x = 0 := hbits.2.1.symm
      have hi2 : Sidorenko.indicator B x = 0 := hbits.2.2.symm
      refine ⟨?_,?_⟩
      · classical
        simpa [Sidorenko.indicator] using hi1
      · classical
        simpa [Sidorenko.indicator] using hi2
    | left =>
      refine hbound_sub B _ (by simpa [stepChoiceExp, hk] using hv2) ?_
      intro x hx
      have hbits := Sidorenko.typeOf_bits (K := K) xs e x
      dsimp only at hbits
      rw [hx.2.1, hk] at hbits
      have hi2 : Sidorenko.indicator B x = 0 := hbits.2.2.symm
      classical
      by_contra hnb; simp [Sidorenko.indicator, hnb] at hi2
    | right =>
      refine hbound_sub A _ (by simpa [stepChoiceExp, hk] using hv1) ?_
      intro x hx
      have hbits := Sidorenko.typeOf_bits (K := K) xs e x
      dsimp only at hbits
      rw [hx.2.1, hk] at hbits
      have hi1 : Sidorenko.indicator A x = 0 := hbits.2.1.symm
      classical
      by_contra hna; simp [Sidorenko.indicator, hna] at hi1
    | both =>
      by_cases ht : Sidorenko.terminal D m e = true
      · simpa only [stepChoiceExp,hk,ht,↓reduceIte] using hamb
      simp only [stepChoiceExp,hk,ht,↓reduceIte]
      refine hbound_sub G _ hw ?_
      intro x hx
      have hbits := Sidorenko.typeOf_bits (K := K) xs e x
      dsimp only at hbits
      rw [hx.2.1, hk] at hbits
      have hig : Sidorenko.indicator G x = 0 := hbits.1.symm
      classical
      by_contra hng; simp [Sidorenko.indicator, hng] at hig
  · haveI : IsEmpty {x : E // P x} := not_nonempty_iff.mp hex
    rw [Nat.card_of_isEmpty]
    exact Nat.zero_le _

/-- Inductive cardinality bound over all reversed-chronological sequences matching `plan`. -/
theorem matchesPlan_card_le [Fintype K] [Finite E] (hω : ω.Nondegenerate)
    (D m : ℕ) (hD : 2 * D = finrank K E)
    (plan : List (Sidorenko.Pair × StepSig)) (hsort : ∀ p ∈ plan, p.1.1 < p.1.2) :
    (Nat.card {xs : List (Sidorenko.Entry E) // MatchesPlan ω plan xs} : ℝ) ≤
      (Fintype.card K : ℝ) ^ planChoiceExp D m plan := by
  induction plan with
  | nil =>
    have hcard : Nat.card {xs : List (Sidorenko.Entry E) // MatchesPlan ω [] xs} ≤ 1 := by
      have hle := Nat.card_le_card_of_injective
        (fun (_ : {xs : List (Sidorenko.Entry E) // MatchesPlan ω [] xs}) => ())
        (by
          intro ⟨a, ha⟩ ⟨b, hb⟩ _
          cases a with
          | nil =>
            cases b with
            | nil => rfl
            | cons _ _ => exact False.elim hb
          | cons _ _ => exact False.elim ha)
      simpa using hle
    simpa [planChoiceExp] using (show (Nat.card _ : ℝ) ≤ 1 by exact_mod_cast hcard)
  | cons p rest ih =>
    obtain ⟨e, sig⟩ := p
    have hsr : ∀ q ∈ rest, q.1.1 < q.1.2 := fun q hq => hsort q (List.mem_cons_of_mem _ hq)
    haveI : Finite {xs : List (Sidorenko.Entry E) // MatchesPlan ω rest xs} :=
      matchesPlan_finite ω rest
    let fiber (xs : {xs : List (Sidorenko.Entry E) // MatchesPlan ω rest xs}) :=
      {x : E //
        x ∈ ω.orthogonal
          (Sidorenko.spanPrefix K (Sidorenko.touches e.1) xs.val ⊔
           Sidorenko.spanPrefix K (Sidorenko.touches e.2) xs.val) ∧
        (Sidorenko.typeOf K xs.val e x).classify = sig.1 ∧
        finrank K ↥(Sidorenko.spanPrefix K (Sidorenko.touches e.1) xs.val ⊓
          Sidorenko.spanPrefix K (Sidorenko.touches e.2) xs.val : Submodule K E) = sig.2.val}
    let enc : {xs : List (Sidorenko.Entry E) // MatchesPlan ω ((e, sig) :: rest) xs} →
        Σ xs : {xs : List (Sidorenko.Entry E) // MatchesPlan ω rest xs}, fiber xs := fun y =>
      match y with
      | ⟨(e', x) :: xs, hy⟩ => ⟨⟨xs, hy.2.1⟩, ⟨x, hy.2.2.1, hy.2.2.2.1, hy.2.2.2.2⟩⟩
      | ⟨[], hy⟩ => False.elim hy
    have henc_inj : Function.Injective enc := by
      intro ⟨a, ha⟩ ⟨b, hb⟩ hxy
      cases a with
      | nil => exact False.elim ha
      | cons ea a' =>
        cases b with
        | nil => exact False.elim hb
        | cons eb b' =>
          have hxs : a' = b' := congrArg (fun z => z.1.val) hxy
          have hx : ea.2 = eb.2 := by
            have := congrArg (fun z => (z.2.val : E)) hxy
            exact this
          have hf1 : ea.1 = e := ha.1
          have hf2 : eb.1 = e := hb.1
          have hea : ea = eb := Prod.ext (hf1.trans hf2.symm) hx
          exact Subtype.ext (by dsimp only; rw [hea, hxs])
    haveI : ∀ xs, Finite (fiber xs) := fun _ => inferInstance
    have hle_sig : (Nat.card {xs : List (Sidorenko.Entry E) // MatchesPlan ω ((e, sig) :: rest) xs} : ℝ) ≤
        Nat.card (Σ xs, fiber xs) := by
      exact_mod_cast Nat.card_le_card_of_injective enc henc_inj
    have hstep (xs : {xs : List (Sidorenko.Entry E) // MatchesPlan ω rest xs}) :
        (Nat.card (fiber xs) : ℝ) ≤ (Fintype.card K : ℝ) ^ stepChoiceExp D m e sig rest := by
      exact_mod_cast step_card_le ω hω D m hD e sig rest hsr xs.val xs.property
    calc
      (Nat.card {xs : List (Sidorenko.Entry E) // MatchesPlan ω ((e, sig) :: rest) xs} : ℝ)
        ≤ Nat.card (Σ xs, fiber xs) := hle_sig
      _ ≤ (Nat.card {xs : List (Sidorenko.Entry E) // MatchesPlan ω rest xs} : ℝ) *
            (Fintype.card K : ℝ) ^ stepChoiceExp D m e sig rest :=
          real_card_sigma_le _ hstep
      _ ≤ (Fintype.card K : ℝ) ^ planChoiceExp D m rest *
            (Fintype.card K : ℝ) ^ stepChoiceExp D m e sig rest :=
          mul_le_mul_of_nonneg_right (ih hsr) (pow_nonneg (Nat.cast_nonneg _) _)
      _ = (Fintype.card K : ℝ) ^ planChoiceExp D m ((e, sig) :: rest) := by
          rw [← pow_add, planChoiceExp, add_comm]


end PlanMatching
end SidorenkoSpansBridge
