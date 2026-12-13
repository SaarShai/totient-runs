import Factors

namespace MarkerSearch
open Nat

/-- The candidate is a nonnegative lift of the current residue. -/
def Reaches (m r M : ℕ) : Prop := ∃ k, m = r + M*k

variable {m r M p i z L : ℕ}

theorem Reaches.le (h : Reaches m r M) : r ≤ m := by
  obtain ⟨k,hk⟩ := h
  exact hk.symm ▸ Nat.le_add_right r (M*k)

theorem Reaches.unique (h : Reaches m r M) (hl : m < L) (hb : L ≤ M) : r = m := by
  obtain ⟨k,hk⟩ := h
  cases k with
  | zero => simpa using hk.symm
  | succ k =>
    have hle : M ≤ m := by
      rw [hk]
      exact le_trans (Nat.le_mul_of_pos_right M (Nat.succ_pos k)) (Nat.le_add_left _ _)
    exact False.elim (Nat.not_le.mpr hl (le_trans hb hle))

/-- One checked modular inverse suffices for either sign. -/
theorem Reaches.lift (h : Reaches m r M) (hp : 0 < p)
    (hi : M * i % p = 1) (hz : m ≡ z [MOD p]) :
    Reaches m (liftRoot r M p i z) (M*p) := by
  obtain ⟨k,hk⟩ := h
  let δ := p - r % p + z
  have er : r + δ ≡ z [MOD p] := by
    calc
      r + δ ≡ r % p + δ [MOD p] := (Nat.mod_modEq r p).symm.add_right _
      _ = p + z := by have := Nat.mod_lt r hp; unfold δ; omega
      _ ≡ z [MOD p] := by
        simpa only [Nat.zero_add] using
          (Nat.modEq_zero_iff_dvd.mpr (dvd_refl p)).add_right z
  have hi' : M * i ≡ 1 [MOD p] := by
    change M * i % p = 1 % p
    rw [← hi, Nat.mod_mod]
  have ek : M*k ≡ δ [MOD p] := by
    apply Nat.ModEq.add_left_cancel' r
    rw [← hk]
    exact hz.trans er.symm
  have rem : k % p = (δ * i) % p := by
    change k ≡ δ * i [MOD p]
    calc
      k = 1 * k := (Nat.one_mul k).symm
      _ ≡ M * i * k [MOD p] := hi'.symm.mul_right k
      _ = M * k * i := Nat.mul_right_comm M i k
      _ ≡ δ * i [MOD p] := ek.mul_right i
  refine ⟨k / p, ?_⟩
  change m = r + M * ((δ * i) % p) + M * p * (k / p)
  rw [← rem, Nat.add_assoc, Nat.mul_assoc, ← Nat.mul_add, Nat.mod_add_div, hk]

theorem right_sign (hp : 0 < p) (h : p ∣ m+1) : m ≡ p-1 [MOD p] := by
  apply Nat.ModEq.add_right_cancel' 1
  rw [Nat.sub_add_cancel hp]
  exact (Nat.modEq_zero_iff_dvd.mpr h).trans
    (Nat.modEq_zero_iff_dvd.mpr (dvd_refl p)).symm

end MarkerSearch
