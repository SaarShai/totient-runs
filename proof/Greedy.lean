import FareyMarker
import MarkerSearch

namespace MarkerSearch
open Nat
set_option maxHeartbeats 800000

/-- Invariant of the unprocessed list. -/
structure Clean (ps : List ℕ) : Prop where
  sorted : ps.Pairwise (· < ·)
  valid : ∀ p ∈ ps, p.Prime ∧ p < cutoff

/-- Every residual factor is still listed or beyond the cutoff. -/
def Covered (ps : List ℕ) (s : Finset ℕ) : Prop :=
  ∀ q ∈ s, q ∈ ps ∨ cutoff ≤ q

def den (s : Finset ℕ) : ℕ := ∏ q ∈ s, q
def num (s : Finset ℕ) : ℕ := ∏ q ∈ s, (q - 1)

/-- The multiplier 2 (or 4 for the joint test) is already in a. -/
structure Fits (L a b : ℕ) (s : Finset ℕ) : Prop where
  size : b * den s ≤ L
  score : a * num s ≤ b * den s

variable {L a b c d f q p n : ℕ} {ps : List ℕ} {s t : Finset ℕ}

theorem Clean.next (h : Clean ps) : Clean ps.tail := by
  cases ps with
  | nil => exact h
  | cons p ps =>
    exact ⟨(List.pairwise_cons.mp h.sorted).2, fun x hx => h.valid x (List.mem_cons_of_mem _ hx)⟩

theorem Clean.head_pos (h : Clean ps) : 0 < ps.headD cutoff := by
  cases ps with
  | nil => exact show 0 < cutoff by decide
  | cons p ps => exact (h.valid p List.mem_cons_self).1.pos

theorem Clean.not_mem_tail (h : Clean (p :: ps)) : p ∉ ps := by
  intro hp
  exact (Nat.lt_irrefl p) ((List.pairwise_cons.mp h.sorted).1 p hp)

theorem Covered.skip (hs : Covered (p :: ps) s) (hp : p ∉ s) : Covered ps s := by
  intro x hx
  rcases hs x hx with hx' | hx'
  · exact .inl ((List.mem_cons.mp hx').resolve_left (by rintro rfl; contradiction))
  · exact .inr hx'

theorem Covered.take (hs : Covered (p :: ps) s) : Covered ps (s.erase p) := by
  intro x hx
  obtain ⟨hne, hxs⟩ := Finset.mem_erase.mp hx
  rcases hs x hxs with hx' | hx'
  · exact .inl ((List.mem_cons.mp hx').resolve_left hne)
  · exact .inr hx'

theorem Covered.positive (hs : Covered ps s) (hc : Clean ps) : 0 < den s := by
  apply Finset.prod_pos
  intro x hx
  rcases hs x hx with hx' | hx'
  · exact (hc.valid _ hx').1.pos
  · exact lt_of_lt_of_le (show 0 < cutoff by decide) hx'

/-- Pick the head itself when present, and any residual factor otherwise.
    In the latter case the head can safely replace it for an optimistic bound. -/
theorem Covered.pick (hs : Covered ps s) (hc : Clean ps) (hne : s.Nonempty) :
    ∃ x ∈ s, ps.headD cutoff ≤ x ∧ Covered ps.tail (s.erase x) := by
  cases ps with
  | nil =>
    obtain ⟨x,hx⟩ := hne
    exact ⟨x,hx,(hs x hx).resolve_left (by simp),
      fun y hy => hs y (Finset.mem_erase.mp hy).2⟩
  | cons p ps =>
    by_cases hp : p ∈ s
    · exact ⟨p, hp, le_rfl, hs.take⟩
    obtain ⟨x,hx⟩ := hne
    have ht := hs.skip hp
    refine ⟨x, hx, ?_, fun y hy => ht y (Finset.mem_erase.mp hy).2⟩
    rcases ht x hx with h | h
    · exact ((List.pairwise_cons.mp hc.sorted).1 x h).le
    · exact le_trans (hc.valid p List.mem_cons_self).2.le h

theorem Fits.peel (h : Fits L a b s) (hp : p ∈ s) :
    Fits L (a * (p-1)) (b*p) (s.erase p) := by
  have e : p * den (s.erase p) = den s :=
    Finset.mul_prod_erase s (fun x => x) hp
  have e' : (p-1) * num (s.erase p) = num s :=
    Finset.mul_prod_erase s (fun x => x-1) hp
  constructor
  · rw [Nat.mul_assoc, e]
    exact h.size
  · rw [Nat.mul_assoc, Nat.mul_assoc b, e, e']
    exact h.score

theorem Fits.cheaper (h : Fits L (a * (q-1)) (b*q) s) (hp : 0 < p) (hpq : p ≤ q) :
    Fits L (a * (p-1)) (b*p) s := by
  have hprod : (p-1) * q ≤ (q-1) * p := by
    rw [Nat.sub_mul, Nat.sub_mul, Nat.one_mul, Nat.one_mul, Nat.mul_comm p q]
    exact Nat.sub_le_sub_left hpq _
  constructor
  · exact le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left b hpq)) h.size
  · apply Nat.le_of_mul_le_mul_right _ (lt_of_lt_of_le hp hpq)
    calc
      a * (p-1) * num s * q = a * num s * ((p-1) * q) := by ac_rfl
      _ ≤ a * num s * ((q-1) * p) := Nat.mul_le_mul_left _ hprod
      _ = a * (q-1) * num s * p := by ac_rfl
      _ ≤ b * q * den s * p := Nat.mul_le_mul_right p h.score
      _ = b * p * den s * q := by ac_rfl

/-- If the actual residual set is nonempty, even the next greedy step fits. -/
theorem Fits.advance (h : Fits L a b s) (hc : Clean ps) (hs : Covered ps s)
    (hne : s.Nonempty) :
    ∃ u, Covered ps.tail u ∧ Fits L (a * (ps.headD cutoff - 1)) (b * ps.headD cutoff) u := by
  obtain ⟨x,hx,hle,hc'⟩ := hs.pick hc hne
  exact ⟨_, hc', (h.peel hx).cheaper hc.head_pos hle⟩

theorem Fits.lower (h : Fits L a b s) (hc : Clean ps) (hs : Covered ps s) : b ≤ L := by
  exact le_trans (Nat.le_mul_of_pos_right b (hs.positive hc)) h.size

/-- Greedy window correctness. The score can only improve with more greedy
    factors, even after the actual residual set has become empty. -/
theorem window_ok (fuel : ℕ) (hc : Clean ps) (hs : Covered ps s)
    (hq : 0 < q) (h : Fits L (a*f) (b*q) s) :
    (window L fuel ps f q).accept a b = true := by
  induction fuel generalizing ps f q s with
  | zero => rfl
  | succ k ih =>
    rw [window, Window.accept]
    let p := ps.headD cutoff
    have hp : 0 < p := hc.head_pos
    have cap : b ≤ L / (q * p) ↔ b * q * p ≤ L := by
      rw [Nat.le_div_iff_mul_le (Nat.mul_pos hq hp), Nat.mul_assoc]
    by_cases hstep : b ≤ L / (q * p)
    · rw [if_pos hstep]
      split
      · rfl
      have go : ∃ u, Covered ps.tail u ∧ Fits L (a*f*(p-1)) (b*q*p) u := by
        by_cases hne : s.Nonempty
        · exact h.advance hc hs hne
        rw [Finset.not_nonempty_iff_eq_empty.mp hne] at h
        have hle : a * f ≤ b * q := by simpa [num,den] using h.score
        refine ⟨∅, by simp [Covered], ?_, ?_⟩
        · simpa [den] using cap.mp hstep
        · simpa [num,den] using Nat.mul_le_mul hle (Nat.sub_le p 1)
      obtain ⟨u,hu,hu'⟩ := go
      apply ih hc.next hu (Nat.mul_pos hq hp)
      rw [← Nat.mul_assoc, ← Nat.mul_assoc]
      exact hu'
    · rw [if_neg hstep, decide_eq_true_eq]
      by_cases hne : s.Nonempty
      · obtain ⟨u,hu,hfit⟩ := h.advance hc hs hne
        exact False.elim (hstep (cap.mpr (hfit.lower hc.next hu)))
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne] at h
        simpa [num,den] using h.score

end MarkerSearch
