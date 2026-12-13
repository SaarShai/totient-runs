import Reach

namespace MarkerSearch
open Nat FareyMarker
set_option maxHeartbeats 1500000

variable {L m r a b c d : ℕ} {ps : List ℕ} {s t : Finset ℕ}

/-- A genuine solution always makes the executable search return true. -/
theorem walk_ok (hm : 2 ≤ m) (hl : m < L) (hc : Clean ps)
    (left : Row ps L (m-1) a b s) (right : Row ps L (m+1) c d t)
    (sep : Disjoint s t) (reach : Reaches m r (2*(b*d))) :
    walk L (build L (tables L ps) (a*c) (b*d)) r a b c d = true := by
  induction ps generalizing a b c d r s t with
  | nil => rfl
  | cons p ps ih =>
    have joint := left.toFits.joint right.toFits sep
    have ha := joint.accept hc (left.cover.union right.cover) 48
    have hb := left.toFits.accept hc left.cover 32
    have hd := right.toFits.accept hc right.cover 32
    have hr := lt_of_le_of_lt reach.le hl
    have hp := (hc.valid p List.mem_cons_self).1.pos
    rw [tables, build, if_pos ha]
    by_cases big : L ≤ 2*(b*d)
    · have h1 := trial_ok hc left
      have h2 := trial_ok hc right
      rw [tables] at h1 h2
      simp only [if_pos big, walk, reach.unique hl big, decide_eq_true hl, h1, h2,
        Bool.true_and]
    · by_cases inv : 2*(b*d) * findInv p (2*(b*d) % p) p % p = 1
      · simp only [if_neg big, if_pos inv, walk, decide_eq_true hr, hb, hd,
          Bool.true_and, Bool.or_eq_true]
        by_cases hps : p ∈ s
        · left
          right
          have hpt : p ∉ t := Finset.disjoint_left.mp sep hps
          have hz : m ≡ 1 [MOD p] :=
            ((Nat.modEq_iff_dvd' (show 1 ≤ m by omega)).mpr
              ((left.mem p List.mem_cons_self).mp hps)).symm
          have lift := reach.lift hp inv hz
          rw [show 2*(b*d)*p = 2*(b*p*d) by ac_rfl] at lift
          have h := ih hc.next (left.take hc hps) (right.skip hpt)
            (sep.mono_left (Finset.erase_subset p s)) lift
          rw [show a*(p-1)*c = a*c*(p-1) by ac_rfl,
              show b*p*d = b*d*p by ac_rfl] at h
          exact h
        · by_cases hpt : p ∈ t
          · right
            have hz := right_sign hp ((right.mem p List.mem_cons_self).mp hpt)
            have lift := reach.lift hp inv hz
            rw [show 2*(b*d)*p = 2*(b*(d*p)) by ac_rfl] at lift
            have h := ih hc.next (left.skip hps) (right.take hc hpt)
              (sep.mono_right (Finset.erase_subset p t)) lift
            rw [← Nat.mul_assoc a, ← Nat.mul_assoc b] at h
            exact h
          · exact Or.inl (Or.inl (ih hc.next (left.skip hps) (right.skip hpt) sep reach))
      · simp only [if_neg big, if_neg inv, walk]

theorem hit_of_center (hm : 2 ≤ m) (hl : m < L) (he : Even m)
    (h₁ : good (m-1)) (h₂ : good (m+1)) : hit L primes = true := by
  have hs := factors_disjoint hm he
  obtain ⟨k,hk⟩ := he
  have hleft := Row.initial (n := m-1) (L := L) (by omega) (by omega) (by omega) h₁
  have hright := Row.initial (n := m+1) (L := L) (by omega) (by omega) (by omega) h₂
  have hr : Reaches m 0 (2*(1*1)) := ⟨k, by omega⟩
  exact walk_ok hm hl clean_primes hleft hright hs hr

theorem exclusion (h : hit (start + 2) primes = false) : NoEarlier := by
  intro m hm hl he h₁ h₂
  have hh := hit_of_center hm hl he h₁ h₂
  exact Bool.false_ne_true (h.symm.trans hh)

#print axioms exclusion
end MarkerSearch
