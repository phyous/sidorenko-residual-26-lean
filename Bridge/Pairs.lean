/- January 1, 2027. Apache-2.0. See LICENSE and NOTICE. -/
import Bridge.Mass

namespace StarCount
open Module Submodule OAI.SidorenkoCounterexample
open scoped BigOperators
noncomputable section
open Classical

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]
variable {ω : LinearMap.BilinForm K E}

theorem pair_step {D b j : ℕ} (U : Submodule K E) (L : Lag ω) (ls : List (Lag ω))
    (hlen : ls.length ≤ 4) (hj : j ≤ 1)
    (hstep : ∀ M ∈ ls, ov L.val M + 2 * finrank K U + ls.length + 1 ≤ D + j)
    (hnext : ∀ T : Submodule K E, finrank K T ≤ finrank K U + 2 → Plan D T ls b) :
    Plan D U (L::L::ls) (b+j+1) := by
  apply Plan.step L [L] ls (b := b+j) 0 hlen
  · intro M hM
    specialize hstep M hM
    omega
  intro x hx
  apply Plan.step L [] ls (b := b) j hlen
  · intro M hM
    specialize hstep M hM
    have ha := ov_join_self U L x hx
    have hb := join_dim U x
    split at hb <;> omega
  intro y _
  apply hnext
  have ha := join_dim U x
  have hb := join_dim (join U x) y
  split at ha <;> split at hb <;> omega

def cap (D : ℕ) := if D ≤ 9 then 4 else 5
def slip (D : ℕ) := if D = 8 then 1 else 0

def ready (D : ℕ) : List (Lag ω) → Prop
  | [] | [_] => True
  | [L,M] => ov L.val M ≤ cap D
  | [L,M,N] => ov L.val M ≤ cap D ∧ ov L.val N ≤ cap D ∧ ov M.val N ≤ 2
  | _ => False

def twice (ls : List (Lag ω)) := ls.flatMap (fun L => [L,L])
def saving (D m : ℕ) := if m = 0 then 0 else if m = 1 then 3 else
    if m = 2 then (if D = 5 then 4 else if D = 6 then 5 else 6) else
    if D ≤ 7 then 6 else if D = 8 then 7 else 9

theorem last_pair {D : ℕ} (U : Submodule K E) (L : Lag ω) : Plan D U [L,L] 1 := by
  exact pair_step U L [] (b:=0) (j:=0) (by simp) (by decide) (by simp)
    (fun T _ => Plan.stop T)


theorem two_blocks {D j : ℕ} (L M : Lag ω) (hj : j ≤ 1)
    (h : ov L.val M + 3 ≤ D + j) :
    Plan D ⊥ (twice [L,M]) (1+j+1) := by
  exact pair_step ⊥ L [M,M] (by simp) hj
    (by simp only [List.mem_cons,List.not_mem_nil, or_false,or_self]
        rintro _ rfl
        simp only [List.length_cons,List.length_nil,finrank_bot]; omega)
    (fun T _ => last_pair T M)

/-- At D=5 and two constraints we expose three slots. The first
neighbor needs just one vector when the two intersect in a hyperplane. -/
theorem ready_plan {D : ℕ} (hd : 5 ≤ D) {ls : List (Lag ω)} (hr : ready D ls) :
    ∃ us ⊆ ls, ∃ b, b + saving D ls.length ≤ 2 * us.length ∧
      Plan D ⊥ us b ∧ us.length ≤ 6 := by
  rcases ls with _ | ⟨L,ls⟩
  · exact ⟨[], by simp, 0, by simp [saving], Plan.stop _, by simp⟩
  rcases ls with _ | ⟨M,ls⟩
  · exact ⟨[L,L], by simp, 1, by simp [saving], last_pair _ L, by simp⟩
  rcases ls with _ | ⟨N,ls⟩
  · change ov L.val M ≤ cap D at hr
    by_cases he : D = 5
    · subst D
      refine ⟨[L,M,M], by simp, 2, by simp [saving],?_,by simp⟩
      apply Plan.step L [] [M,M] (b := 1) 1 (by simp)
      · intro W hW
        simp only [List.mem_cons,List.not_mem_nil,or_false,or_self] at hW
        subst W
        change ov L.val M ≤ 4 at hr
        simp only [List.length_cons,List.length_nil,finrank_bot]
        omega
      exact fun x _ => last_pair _ M
    let j := if D = 6 then 1 else 0
    have hj : j ≤ 1 := by unfold j; split <;> decide
    refine ⟨[L,L,M,M], by simp, 1+j+1, ?_, two_blocks L M hj ?_, by simp⟩
    · simp [saving,j,he]; split_ifs <;> omega
    · unfold j cap at *
      split_ifs at * <;> omega
  rcases ls with _ | ⟨P,ls⟩
  · change ov L.val M ≤ cap D ∧ ov L.val N ≤ cap D ∧ ov M.val N ≤ 2 at hr
    by_cases hlow : D ≤ 7
    · exact ⟨[M,M,N,N], by simp, 1+0+1,
        by simp [saving,hlow], two_blocks M N (by decide) (by omega), by simp⟩
    have hj : slip D ≤ 1 := by unfold slip; split <;> omega
    have hc : cap D + 5 ≤ D + slip D := by unfold cap slip; split_ifs <;> omega
    have ht : 9 ≤ D + slip D := by unfold slip; split <;> omega
    refine ⟨[L,L,M,M,N,N], by simp, 1+slip D+1+slip D+1, ?_, ?_, by simp⟩
    · simp [saving,hlow,slip]; split_ifs <;> omega
    apply pair_step ⊥ L [M,M,N,N] (by simp) hj
    · intro W hW
      simp only [List.length_cons,List.length_nil,finrank_bot]
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hW
      rcases hW with rfl|rfl|rfl|rfl <;> omega
    intro V hV
    rw [finrank_bot] at hV
    apply pair_step V M [N,N] (by simp) hj
    · intro W hW
      simp only [List.length_cons,List.length_nil]
      simp only [List.mem_cons,List.not_mem_nil,or_false,or_self] at hW
      subst W
      omega
    exact fun T _ => last_pair T N
  · exact False.elim hr

end
end StarCount
