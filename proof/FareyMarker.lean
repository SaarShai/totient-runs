import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime

/-! The finite witness and the reduction to a search over even centers.
The search itself is an external proof obligation, called NoEarlier below. -/
namespace FareyMarker
open Nat
set_option maxHeartbeats 2000000

def good (n : ℕ) : Prop := 2 * n.totient ≤ n

theorem even_good (n : ℕ) (he : Even n) : good n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases even_iff_two_dvd.mp he with ⟨k, rfl⟩
    unfold good
    by_cases hk : k = 0
    · subst k
      simp
    rcases Nat.even_or_odd k with ev | od
    · rw [Nat.totient_two_mul_of_even ev]
      exact Nat.mul_le_mul_left 2 (ih k (by omega) ev)
    · rw [Nat.totient_two_mul_of_odd od]
      exact Nat.mul_le_mul_left 2 (Nat.totient_le k)

theorem odd_0 : Nat.totient 1255062759604928928164665 = 627300437223767408640000 := by
  rw [show 1255062759604928928164665 = 5 * 251012551920985785632933 by decide +kernel,
      Nat.totient_mul (show Nat.Coprime 5 251012551920985785632933 by decide +kernel)]
  rw [Nat.totient_prime (show Nat.Prime 5 by norm_num)]
  rw [show 251012551920985785632933 = 7 * 35858935988712255090419 by decide +kernel,
      Nat.totient_mul (show Nat.Coprime 7 35858935988712255090419 by decide +kernel)]
  rw [Nat.totient_prime (show Nat.Prime 7 by norm_num)]
  rw [show 35858935988712255090419 = 11 * 3259903271701114099129 by decide +kernel,
      Nat.totient_mul (show Nat.Coprime 11 3259903271701114099129 by decide +kernel)]
  rw [Nat.totient_prime (show Nat.Prime 11 by norm_num)]
  rw [show 3259903271701114099129 = 361 * 9030202968701147089 by decide +kernel,
      Nat.totient_mul (show Nat.Coprime 361 9030202968701147089 by decide +kernel)]
  rw [show 361 = 19 ^ (1 + 1) by decide +kernel,
      Nat.totient_prime_pow_succ (show Nat.Prime 19 by norm_num) 1]
  rw [show 9030202968701147089 = 23 * 392617520378310743 by decide +kernel,
      Nat.totient_mul (show Nat.Coprime 23 392617520378310743 by decide +kernel)]
  rw [Nat.totient_prime (show Nat.Prime 23 by norm_num)]
  rw [show 392617520378310743 = 31 * 12665081302526153 by decide +kernel,
      Nat.totient_mul (show Nat.Coprime 31 12665081302526153 by decide +kernel)]
  rw [Nat.totient_prime (show Nat.Prime 31 by norm_num)]
  rw [show 12665081302526153 = 37 * 342299494662869 by decide +kernel,
      Nat.totient_mul (show Nat.Coprime 37 342299494662869 by decide +kernel)]
  rw [Nat.totient_prime (show Nat.Prime 37 by norm_num)]
  rw [show 342299494662869 = 41 * 8348768162509 by decide +kernel,
      Nat.totient_mul (show Nat.Coprime 41 8348768162509 by decide +kernel)]
  rw [Nat.totient_prime (show Nat.Prime 41 by norm_num)]
  rw [show 8348768162509 = 71 * 117588283979 by decide +kernel,
      Nat.totient_mul (show Nat.Coprime 71 117588283979 by decide +kernel)]
  rw [Nat.totient_prime (show Nat.Prime 71 by norm_num)]
  rw [show 117588283979 = 83 * 1416726313 by decide +kernel,
      Nat.totient_mul (show Nat.Coprime 83 1416726313 by decide +kernel)]
  rw [Nat.totient_prime (show Nat.Prime 83 by norm_num)]
  rw [show 1416726313 = 113 * 12537401 by decide +kernel,
      Nat.totient_mul (show Nat.Coprime 113 12537401 by decide +kernel)]
  rw [Nat.totient_prime (show Nat.Prime 113 by norm_num)]
  rw [show 12537401 = 439 * 28559 by decide +kernel,
      Nat.totient_mul (show Nat.Coprime 439 28559 by decide +kernel)]
  rw [Nat.totient_prime (show Nat.Prime 439 by norm_num)]
  rw [Nat.totient_prime (show Nat.Prime 28559 by norm_num)]
  decide +kernel

theorem odd_1 : Nat.totient 1255062759604928928164667 = 627468935376243303383040 := by
  rw [show 1255062759604928928164667 = 3 * 418354253201642976054889 by decide +kernel,
      Nat.totient_mul (show Nat.Coprime 3 418354253201642976054889 by decide +kernel)]
  rw [Nat.totient_prime (show Nat.Prime 3 by norm_num)]
  rw [show 418354253201642976054889 = 13 * 32181096400126382773453 by decide +kernel,
      Nat.totient_mul (show Nat.Coprime 13 32181096400126382773453 by decide +kernel)]
  rw [Nat.totient_prime (show Nat.Prime 13 by norm_num)]
  rw [show 32181096400126382773453 = 17 * 1893005670595669574909 by decide +kernel,
      Nat.totient_mul (show Nat.Coprime 17 1893005670595669574909 by decide +kernel)]
  rw [Nat.totient_prime (show Nat.Prime 17 by norm_num)]
  rw [show 1893005670595669574909 = 29 * 65276057606747226721 by decide +kernel,
      Nat.totient_mul (show Nat.Coprime 29 65276057606747226721 by decide +kernel)]
  rw [Nat.totient_prime (show Nat.Prime 29 by norm_num)]
  rw [show 65276057606747226721 = 43 * 1518047851319702947 by decide +kernel,
      Nat.totient_mul (show Nat.Coprime 43 1518047851319702947 by decide +kernel)]
  rw [Nat.totient_prime (show Nat.Prime 43 by norm_num)]
  rw [show 1518047851319702947 = 47 * 32298890453610701 by decide +kernel,
      Nat.totient_mul (show Nat.Coprime 47 32298890453610701 by decide +kernel)]
  rw [Nat.totient_prime (show Nat.Prime 47 by norm_num)]
  rw [show 32298890453610701 = 53 * 609413027426617 by decide +kernel,
      Nat.totient_mul (show Nat.Coprime 53 609413027426617 by decide +kernel)]
  rw [Nat.totient_prime (show Nat.Prime 53 by norm_num)]
  rw [show 609413027426617 = 59 * 10329034363163 by decide +kernel,
      Nat.totient_mul (show Nat.Coprime 59 10329034363163 by decide +kernel)]
  rw [Nat.totient_prime (show Nat.Prime 59 by norm_num)]
  rw [show 10329034363163 = 61 * 169328432183 by decide +kernel,
      Nat.totient_mul (show Nat.Coprime 61 169328432183 by decide +kernel)]
  rw [Nat.totient_prime (show Nat.Prime 61 by norm_num)]
  rw [show 169328432183 = 103 * 1643965361 by decide +kernel,
      Nat.totient_mul (show Nat.Coprime 103 1643965361 by decide +kernel)]
  rw [Nat.totient_prime (show Nat.Prime 103 by norm_num)]
  rw [show 1643965361 = 277 * 5934893 by decide +kernel,
      Nat.totient_mul (show Nat.Coprime 277 5934893 by decide +kernel)]
  rw [Nat.totient_prime (show Nat.Prime 277 by norm_num)]
  rw [show 5934893 = 1427 * 4159 by decide +kernel,
      Nat.totient_mul (show Nat.Coprime 1427 4159 by decide +kernel)]
  rw [Nat.totient_prime (show Nat.Prime 1427 by norm_num)]
  rw [Nat.totient_prime (show Nat.Prime 4159 by norm_num)]

def start : ℕ := 1255062759604928928164664

theorem witness : ∀ j : ℕ, j < 5 → good (start + j) := by
  intro j hj
  have five : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
  rcases five with rfl | rfl | rfl | rfl | rfl
  · exact even_good _ (even_iff_two_dvd.mpr (by unfold start; decide +kernel))
  · rw [show start + 1 = 1255062759604928928164665 by unfold start; decide +kernel]
    unfold good
    rw [odd_0]
    decide +kernel
  · exact even_good _ (even_iff_two_dvd.mpr (by unfold start; decide +kernel))
  · rw [show start + 3 = 1255062759604928928164667 by unfold start; decide +kernel]
    unfold good
    rw [odd_1]
    decide +kernel
  · exact even_good _ (even_iff_two_dvd.mpr (by unfold start; decide +kernel))

def NoEarlier : Prop :=
  ∀ m : ℕ, 2 ≤ m → m < start + 2 → Even m → good (m-1) → good (m+1) → False

theorem reduction (check : NoEarlier) (n : ℕ) (positive : 0 < n)
    (run : ∀ j : ℕ, j < 4 → good (n+j)) : start ≤ n := by
  by_contra h
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · refine check (n + 2) (by omega) (by omega) ⟨k+1, by omega⟩ ?_ ?_
    · rw [show n + 2 - 1 = n + 1 by omega]
      exact run 1 (by decide)
    · exact run 3 (by decide)
  · refine check (n + 1) (by omega) (by omega) ⟨k+1, by omega⟩ ?_ ?_
    · rw [show n + 1 - 1 = n + 0 by omega]
      exact run 0 (by decide)
    · exact run 2 (by decide)

#print axioms witness
#print axioms reduction
end FareyMarker
