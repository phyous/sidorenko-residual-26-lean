/- Copyright (c) 2026. Apache-2.0; see LICENSE and NOTICE. -/
/- Modified January 1, 2027 from Priyam Awasthi's SpansBridge.lean
(c326ddc2c43c13a4cdb2691b86031a6d9533a29a), Apache-2.0. See NOTICE.
New two-regime net exponent identity and structural defect test. -/
import Bridge.Plans
namespace SidorenkoSpansBridge

open Module Submodule
open scoped BigOperators
open OAI.SidorenkoCounterexample

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]
variable (ω : LinearMap.BilinForm K E)
/-! ### Exact exponent telescoping identity -/

noncomputable def localTerm (D x : ℕ) : ℝ :=
  -(D : ℝ) * (x : ℝ) + (x : ℝ) * ((x : ℝ) - 1) / 2

theorem localTerm_succ (D x : ℕ) :
    localTerm D (x + 1) = localTerm D x - (D : ℝ) + (x : ℝ) := by
  unfold localTerm
  push_cast
  ring

theorem sum_localTerm_step (D : ℕ) (f : Fin 13 → ℕ) (a₁ a₂ : Fin 13) (hne : a₁ ≠ a₂)
    (g₁ g₂ : ℕ) :
    (∑ a : Fin 13, localTerm D (f a + (if a = a₁ then g₁ else 0) + (if a = a₂ then g₂ else 0))) =
      (∑ a : Fin 13, localTerm D (f a)) +
        (localTerm D (f a₁ + g₁) - localTerm D (f a₁)) +
        (localTerm D (f a₂ + g₂) - localTerm D (f a₂)) := by
  have hpt (a : Fin 13) :
      localTerm D (f a + (if a = a₁ then g₁ else 0) + (if a = a₂ then g₂ else 0)) =
        localTerm D (f a) +
          (if a = a₁ then localTerm D (f a₁ + g₁) - localTerm D (f a₁) else 0) +
          (if a = a₂ then localTerm D (f a₂ + g₂) - localTerm D (f a₂) else 0) := by
    by_cases h1 : a = a₁
    · have h2 : a ≠ a₂ := h1 ▸ hne
      subst h1; simp [h2]
    · by_cases h2 : a = a₂
      · subst h2; simp [h1]
      · simp [h1, h2]
  simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem plan_exp_identity {D : ℕ} (m : ℕ) (hD : 2 * D = finrank K E)
    {plan : List (Sidorenko.Pair × StepSig)}
    (hsort : ∀ p ∈ plan, p.1.1 < p.1.2)
    {xs : List (Sidorenko.Entry E)} (hm : MatchesPlan ω plan xs) :
    (planChoiceExp D m plan : ℝ) +
        containmentExponent D (fun a => planLocalDim a plan) =
      (planResidualSum D m plan : ℝ) := by
  induction plan generalizing xs with
  | nil =>
    simp [planChoiceExp, containmentExponent, localTerm, planLocalDim, planResidualSum]
  | cons p rest ih =>
    obtain ⟨e, sig⟩ := p
    cases xs with
    | nil => exact False.elim hm
    | cons ex xs =>
      obtain ⟨heq, hrest, _, _, hpi⟩ := hm
      rcases ex with ⟨e', x⟩; dsimp only at heq hpi ⊢; subst e'
      have hsr : ∀ q ∈ rest, q.1.1 < q.1.2 := fun q hq => hsort q (List.mem_cons_of_mem _ hq)
      have hne : e.1 ≠ e.2 := ne_of_lt (hsort (e, sig) List.mem_cons_self)
      have hv1 := matchesPlan_localDim ω hrest hsr e.1
      have hv2 := matchesPlan_localDim ω hrest hsr e.2
      let A := Sidorenko.spanPrefix K (Sidorenko.touches e.1) xs
      let B := Sidorenko.spanPrefix K (Sidorenko.touches e.2) xs
      have hpi_le_v1 : sig.2.val ≤ planLocalDim e.1 rest := by
        rw [← hpi, ← hv1]; exact Submodule.finrank_mono inf_le_left
      have hsup_eq : planLocalDim e.1 rest + planLocalDim e.2 rest - sig.2.val =
          finrank K ↥(A ⊔ B : Submodule K E) := by
        have hsup := Submodule.finrank_sup_add_finrank_inf_eq A B
        rw [hv1, hv2, hpi] at hsup
        omega
      have hsup_le : planLocalDim e.1 rest + planLocalDim e.2 rest - sig.2.val ≤ 2 * D := by
        rw [hsup_eq, hD]
        exact Submodule.finrank_le _
      have hih := ih hsr hrest
      have hstep_cont :
          containmentExponent D (fun a => planLocalDim a ((e, sig) :: rest)) =
            containmentExponent D (fun a => planLocalDim a rest) +
              (localTerm D (planLocalDim e.1 rest + sig.1.l₁) - localTerm D (planLocalDim e.1 rest)) +
              (localTerm D (planLocalDim e.2 rest + sig.1.l₂) - localTerm D (planLocalDim e.2 rest)) := by
        exact sum_localTerm_step D (fun a => planLocalDim a rest) e.1 e.2 hne sig.1.l₁ sig.1.l₂
      rw [hstep_cont]
      have hstep_cast :
          (planChoiceExp D m ((e, sig) :: rest) : ℝ) =
            (stepChoiceExp D m e sig rest : ℝ) + (planChoiceExp D m rest : ℝ) := by
        simp [planChoiceExp]
      rw [hstep_cast]
      have hc : ((2 * D - (planLocalDim e.1 rest + planLocalDim e.2 rest - sig.2.val) : ℕ) : ℝ) =
            2 * (D : ℝ) - ((planLocalDim e.1 rest : ℝ) + (planLocalDim e.2 rest : ℝ) -
              (sig.2.val : ℝ)) := by
        rw [Nat.cast_sub hsup_le, Nat.cast_sub
          (show sig.2.val ≤ planLocalDim e.1 rest + planLocalDim e.2 rest by omega)]
        push_cast
        rfl
      cases hk : sig.1 <;> cases ht : Sidorenko.terminal D m e <;>
        simp only [stepChoiceExp,planResidualSum,hk,ht,Bool.false_eq_true,↓reduceIte,
          Sidorenko.Kind.l₁,Sidorenko.Kind.l₂,Nat.add_zero,localTerm_succ,hc] <;>
        push_cast <;> linarith only [hih]

/-! ### Extract the canonical signature sequence from any placed basis -/

theorem entry_pi_lt_thirteen (basis : Sidorenko.Pair → Option (E × E))
    (later : List (Sidorenko.Entry E)) (e : Sidorenko.Pair) (x : E)
    (base : List (Sidorenko.Entry E))
    (hseq : later ++ (e, x) :: base = Sidorenko.placed basis) :
    finrank K ↥(Sidorenko.spanPrefix K (Sidorenko.touches e.1) base ⊓
      Sidorenko.spanPrefix K (Sidorenko.touches e.2) base : Submodule K E) < 13 := by
  have he_mem : e ∈ Sidorenko.allowed :=
    Sidorenko.placed_member_edge_allowed basis (e, x) (by rw [← hseq]; simp)
  have hle_deg : finrank K (Sidorenko.spanPrefix K (Sidorenko.touches e.1) base) ≤
      2 * Sidorenko.degree e.1 := by
    calc
      finrank K (Sidorenko.spanPrefix K (Sidorenko.touches e.1) base)
        = Sidorenko.growth K (Sidorenko.touches e.1) (Sidorenko.touches e.1) base :=
            Sidorenko.finrank_prefix _ _
      _ ≤ base.countP (fun ex => Sidorenko.touches e.1 ex.1) := by
            clear hseq he_mem
            induction base with
            | nil => simp [Sidorenko.growth]
            | cons ex bs ih =>
              obtain ⟨f, y⟩ := ex
              cases hf : Sidorenko.touches e.1 f with
              | false => simp [Sidorenko.growth, hf, List.countP_cons, ih]
              | true =>
                have hi := Sidorenko.indicator_le_one (K := K)
                  (Sidorenko.spanPrefix K (Sidorenko.touches e.1) bs) y
                simp only [Sidorenko.growth, hf, ite_true, List.countP_cons]
                omega
      _ ≤ (Sidorenko.placed basis).countP (fun ex => Sidorenko.touches e.1 ex.1) := by
            rw [← hseq, List.countP_append, List.countP_cons]; omega
      _ ≤ 2 * Sidorenko.degree e.1 := Sidorenko.placed_slots basis e.1
  have hdeg_le : Sidorenko.degree e.1 ≤ 6 := by
    have ha : ∀ a : Fin 13, Sidorenko.degree a ≤ 6 := by decide
    exact ha e.1
  have hinf := Submodule.finrank_mono
    (inf_le_left : Sidorenko.spanPrefix K (Sidorenko.touches e.1) base ⊓
      Sidorenko.spanPrefix K (Sidorenko.touches e.2) base ≤
      Sidorenko.spanPrefix K (Sidorenko.touches e.1) base)
  omega

noncomputable def extractSigs (xs : List (Sidorenko.Entry E)) : List StepSig :=
  match xs with
  | [] => []
  | (e, x) :: rest =>
      let t := Sidorenko.termOf K e x rest
      (t.step.kind, ⟨t.pi % 13, Nat.mod_lt _ (by decide)⟩) :: extractSigs rest

theorem extractSigs_length (xs : List (Sidorenko.Entry E)) :
    (extractSigs (K := K) xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons ex xs ih =>
    obtain ⟨e, x⟩ := ex
    simp [extractSigs, ih]

theorem matchesPlan_extractSigs (h : Fin 33 → ℕ) (L : NonDirectPairProfile ω h)
    (b : ValidBasis ω h L) :
    ∀ (later xs : List (Sidorenko.Entry E)),
      later ++ xs = Sidorenko.placed (toOptionBasis ω h L b) →
      MatchesPlan ω (mkPlan (xs.map Prod.fst) (extractSigs (K := K) xs)) xs := by
  intro later xs
  induction xs generalizing later with
  | nil => intro _; trivial
  | cons ex xs ih =>
    obtain ⟨e, x⟩ := ex
    intro hseq
    have hlt := entry_pi_lt_thirteen (K := K) (toOptionBasis ω h L b) later e x xs hseq
    have horth := placed_entry_orthogonal ω h L b later e x xs hseq
    have htail : (later ++ [(e, x)]) ++ xs = Sidorenko.placed (toOptionBasis ω h L b) := by
      simpa [List.append_assoc] using hseq
    refine ⟨rfl, ih (later ++ [(e, x)]) htail, horth, rfl, ?_⟩
    exact (Nat.mod_eq_of_lt hlt).symm

/-- Bridge from `∑ a, finrank (spanPrefix (touches a) xs)` to `stepsAfter.map (l₁ + l₂)`. -/
theorem sum_local_finrank_eq_stepsAfter (xs : List (Sidorenko.Entry E))
    (hsort : ∀ ex ∈ xs, ex.1.1 < ex.1.2) :
    (∑ a : Fin 13, finrank K (Sidorenko.spanPrefix K (Sidorenko.touches a) xs)) =
      ((Sidorenko.stepsAfter K [] xs).map fun s => s.kind.l₁ + s.kind.l₂).sum := by
  induction xs with
  | nil =>
    simp only [Sidorenko.spanPrefix, Sidorenko.stepsAfter, Sidorenko.termsAfter,
      List.map_nil, List.sum_nil]
    exact Finset.sum_eq_zero fun _ _ => finrank_bot K E
  | cons ex xs ih =>
    obtain ⟨e, x⟩ := ex
    have hne : e.1 ≠ e.2 := ne_of_lt (hsort (e, x) List.mem_cons_self)
    have hsr : ∀ ey ∈ xs, ey.1.1 < ey.1.2 := fun ey hy => hsort ey (List.mem_cons_of_mem _ hy)
    have hbits := Sidorenko.typeOf_bits (K := K) xs e x
    have hpt (a : Fin 13) :
        finrank K (Sidorenko.spanPrefix K (Sidorenko.touches a) ((e, x) :: xs)) =
          finrank K (Sidorenko.spanPrefix K (Sidorenko.touches a) xs) +
            (if a = e.1 then (Sidorenko.typeOf K xs e x).classify.l₁ else 0) +
            (if a = e.2 then (Sidorenko.typeOf K xs e x).classify.l₂ else 0) := by
      by_cases h1 : a = e.1
      · have h2 : a ≠ e.2 := h1 ▸ hne
        have ht : Sidorenko.touches a e = true := by simp [Sidorenko.touches, h1]
        rw [Sidorenko.spanPrefix, ite_eq_left ht, ite_eq_left h1, ite_eq_right h2, Nat.add_zero,
          Sidorenko.finrank_insert, hbits.2.1]
        simp only [Sidorenko.typeOf, h1]
      · by_cases h2 : a = e.2
        · have ht : Sidorenko.touches a e = true := by simp [Sidorenko.touches, h2]
          rw [Sidorenko.spanPrefix, ite_eq_left ht, ite_eq_right h1, ite_eq_left h2, Nat.add_zero,
            Sidorenko.finrank_insert, hbits.2.2]
          simp only [Sidorenko.typeOf, h2]
        · have ht : Sidorenko.touches a e = false := by simp [Sidorenko.touches, h1, h2]
          rw [Sidorenko.spanPrefix, ite_eq_right (by simp [ht]), ite_eq_right h1, ite_eq_right h2,
            Nat.add_zero]
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [ih hsr]
    simp only [Sidorenko.stepsAfter, Sidorenko.termsAfter, List.append_nil, List.map_cons,
      List.sum_cons, Sidorenko.termOf]
    omega

theorem defect_pos_of_nondirect (h : Fin 33 → ℕ) (hh : ∀ e, h e = 0 ∨ h e = 2)
    (hsupp : ∀ e, separationCount e = 1 ∨ h e = 0)
    (L : NonDirectPairProfile ω h) (b : ValidBasis ω h L) :
    0 < ((Sidorenko.stepsAfter K [] (Sidorenko.placed (toOptionBasis ω h L b))).map
      fun s => s.kind.singleBit).sum + 2 *
      ((Sidorenko.stepsAfter K [] (Sidorenko.placed (toOptionBasis ω h L b))).map
      fun s => s.kind.bothBit).sum := by
  let xs := Sidorenko.placed (toOptionBasis ω h L b)
  have hstrict := indexed_strict_span (pairSpaces ω L.val.val) L.property
  rw [iSup_pairSpaces_eq_spanPrefix ω h hh hsupp L b] at hstrict
  have hsum : (∑ a : Fin 13, finrank K (incidentSpan (pairSpaces ω L.val.val) a)) =
      ∑ a : Fin 13, finrank K (Sidorenko.spanPrefix K (Sidorenko.touches a) xs) :=
    Finset.sum_congr rfl fun a _ =>
      congrArg (fun S : Submodule K E => finrank K S)
        (incidentSpan_pairSpaces_eq_spanPrefix ω h hh hsupp L b a)
  rw [hsum] at hstrict
  have hsort : ∀ ex ∈ xs, ex.1.1 < ex.1.2 := fun ex hex =>
    Sidorenko.allowed_member_sorted ex.1 (Sidorenko.placed_member_edge_allowed _ ex hex)
  rw [sum_local_finrank_eq_stepsAfter xs hsort] at hstrict
  have hsub : 1 ≤ ((Sidorenko.stepsAfter K [] xs).map (fun s => s.kind.l₁ + s.kind.l₂)).sum -
      2 * finrank K (Sidorenko.spanPrefix K Sidorenko.allPairs xs) :=
    Nat.le_sub_of_add_le (by simpa [Nat.add_comm] using hstrict)
  exact (Sidorenko.placed_defect_formula (K := K) (toOptionBasis ω h L b)) ▸ hsub

end SidorenkoSpansBridge
