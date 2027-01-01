/- January 1, 2027. Apache-2.0. See LICENSE and NOTICE. -/
import Sidorenko.Charges

namespace Sidorenko
open List

def cross (ss : List Step) (ls : List Pair) : Nat :=
  (ss.map (fun s => out s ls)).sum

theorem cross_cons (ss : List Step) (e : Pair) (ls : List Pair) :
    cross ss (e::ls) = (ss.map (fun s => charge s e)).sum + cross ss ls := by
  simp only [cross, out, map_cons, sum_cons, map_sum_add]

theorem extra_detects (D m : Nat) (ts : List Term) :
    0 ≤ (ts.map (extra D m)).sum ∧
    (0 < ((ts.map Term.step).map fun s => s.kind.singleBit).sum +
       2 * ((ts.map Term.step).map fun s => s.kind.bothBit).sum →
       bonus D m ≤ (ts.map (extra D m)).sum) := by
  have h0 : 0 ≤ bonus D m := le_max_left _ _
  induction ts with
  | nil => simp
  | cons t ts ih =>
    simp only [Kind.singleBit, Kind.bothBit] at ih
    cases h : t.step.kind <;>
      simp only [map_cons, sum_cons, extra, h, Kind.singleBit, Kind.bothBit,
        Kind.nondef, Bool.false_eq_true, ↓reduceIte] <;> omega

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem transfer_aux (D m : Nat) (basis : Pair → Option (V × V))
    (hD : m + 9 ≤ D) (hm : placedActiveCount basis = m)
    (now later : List (Entry V)) (hseq : later ++ now = placed basis) :
    ((termsAfter K [] now).map (fee D m)).sum +
      ((termsAfter K [] now).map (extra D m)).sum +
      (cross (stepsAfter K [] now) (later.map Prod.fst).reverse : Int)
    ≤ bank D m (later.map Prod.fst).reverse (now.map Prod.fst) := by
  induction now generalizing later with
  | nil => simp [stepsAfter,termsAfter,cross,bank]
  | cons ex base ih =>
    rcases ex with ⟨e,x⟩
    have h1 := raw_placed (K := K) D m basis base later e x hseq hD hm
    have hs : ∀ z ∈ (e,x)::base, z.1.1 < z.1.2 := by
      intro z hz
      exact allowed_member_sorted _ (placed_member_edge_allowed basis z
        (by rw [← hseq]; exact mem_append_right _ hz))
    have h2 := all_pi_le_charge (K := K) e x base (hs _ (mem_cons_self ..))
      (fun z hz => hs _ (mem_cons_of_mem _ hz))
    have h3 := fee_le D m (termOf K e x base)
    specialize ih (later ++ [(e,x)]) (by simpa using hseq)
    have hrev : ((later ++ [(e,x)]).map Prod.fst).reverse =
        e :: (later.map Prod.fst).reverse := by simp
    rw [hrev, cross_cons] at ih
    have hcons : stepsAfter K [] ((e,x)::base) =
        (termOf K e x base).step :: stepsAfter K [] base := by
      simp only [stepsAfter,termsAfter,map_cons,append_nil]
    have hcross (s : Step) (ss : List Step) (l : List Pair) :
        cross (s::ss) l = out s l + cross ss l := by simp [cross]
    rw [hcons,hcross,termsAfter,append_nil,map_cons,sum_cons,map_cons,sum_cons,map_cons,bank]
    dsimp only
    omega

theorem fee_bound (D m : Nat) (basis : Pair → Option (V × V))
    (hD : m + 9 ≤ D) (hm : placedActiveCount basis = m)
    (hdef : 0 < ((stepsAfter K [] (placed basis)).map fun s => s.kind.singleBit).sum +
       2 * ((stepsAfter K [] (placed basis)).map fun s => s.kind.bothBit).sum) :
    ((termsAfter K [] (placed basis)).map (fee D m)).sum ≤ 2 * (m : Int) - D + 8 := by
  have h0 := (extra_detects D m (termsAfter K [] (placed basis))).2 hdef
  have h1 := transfer_aux (K := K) D m basis hD hm (placed basis) [] (by simp)
  rw [map_nil,reverse_nil] at h1
  have h2 := bank_placed basis D m hm hD
  omega

end Sidorenko
