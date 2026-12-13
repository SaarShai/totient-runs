import Greedy

namespace MarkerSearch
open Nat FareyMarker
set_option maxHeartbeats 800000

/-- All odd primes strictly below the fallback bound. -/
def primes : List ℕ :=
  (List.range' 3 (cutoff - 3)).filter (fun p => decide p.Prime)

theorem mem_primes {p : ℕ} : p ∈ primes ↔ p.Prime ∧ 3 ≤ p ∧ p < cutoff := by
  simp only [primes, List.mem_filter, decide_eq_true_eq, List.mem_range', Nat.one_mul]
  constructor
  · rintro ⟨⟨i, hi, rfl⟩, hp⟩
    exact ⟨hp, by omega, by omega⟩
  · rintro ⟨hp, hl, hu⟩
    exact ⟨⟨p-3, by omega, by omega⟩, hp⟩

theorem clean_primes : Clean primes := by
  constructor
  · exact List.Pairwise.filter _ (List.pairwise_lt_range' 1)
  · intro p hp
    obtain ⟨h,_,hlt⟩ := mem_primes.mp hp
    exact ⟨h,hlt⟩

/-- A side of the search. The remaining factors include exactly the primes
    in the suffix which divide n, and possibly other primes beyond the table. -/
structure Row (ps : List ℕ) (L n a b : ℕ) (s : Finset ℕ) : Prop extends Fits L a b s where
  cover : Covered ps s
  mem : ∀ p ∈ ps, p ∈ s ↔ p ∣ n

variable {L n m a b c d p : ℕ} {ps : List ℕ} {s t : Finset ℕ}

theorem Row.initial (hpos : 0 < n) (hodd : n % 2 = 1) (hle : n ≤ L)
    (hg : good n) : Row primes L n 2 1 n.primeFactors := by
  constructor
  · constructor
    · rw [Nat.one_mul]
      exact le_trans (Nat.le_of_dvd hpos (Nat.prod_primeFactors_dvd n)) hle
    · rw [Nat.one_mul]
      apply Nat.le_of_mul_le_mul_left _ hpos
      calc
        n * (2 * num n.primeFactors) = 2 * (n * num n.primeFactors) := by ac_rfl
        _ = 2 * (n.totient * den n.primeFactors) := by
          rw [den, Nat.totient_mul_prod_primeFactors, num]
        _ = 2 * n.totient * den n.primeFactors := (Nat.mul_assoc _ _ _).symm
        _ ≤ n * den n.primeFactors := Nat.mul_le_mul_right _ hg
  · intro x hx
    obtain ⟨hprime,hdvd,_⟩ := Nat.mem_primeFactors.mp hx
    by_cases h : x < cutoff
    · left
      refine mem_primes.mpr ⟨hprime, ?_, h⟩
      have htwo := hprime.two_le
      have hn : x ≠ 2 := by
        rintro rfl
        have := Nat.dvd_iff_mod_eq_zero.mp hdvd
        omega
      omega
    · exact .inr (le_of_not_gt h)
  · intro x hx
    rw [Nat.mem_primeFactors]
    exact ⟨fun h => h.2.1, fun h => ⟨(mem_primes.mp hx).1, h, hpos.ne'⟩⟩

theorem factors_disjoint (h : 2 ≤ m) (he : Even m) :
    Disjoint (m-1).primeFactors (m+1).primeFactors := by
  apply Finset.disjoint_left.mpr
  intro p hp hq
  have h1 := (Nat.mem_primeFactors.mp hp).2.1
  have h2 := (Nat.mem_primeFactors.mp hq).2.1
  have hd : p ∣ 2 := by
    rw [show 2 = (m+1)-(m-1) by omega]
    exact Nat.dvd_sub h2 h1
  rcases (Nat.dvd_prime Nat.prime_two).mp hd with h3 | h3
  · exact ((Nat.mem_primeFactors.mp hp).1.ne_one h3)
  · subst p
    obtain ⟨k,hk⟩ := he
    have := Nat.dvd_iff_mod_eq_zero.mp h1
    omega

theorem Row.skip (h : Row (p :: ps) L n a b s) (hp : p ∉ s) :
    Row ps L n a b s :=
  ⟨h.toFits, h.cover.skip hp, fun x hx => h.mem x (List.mem_cons_of_mem p hx)⟩

theorem Row.take (h : Row (p :: ps) L n a b s) (hc : Clean (p :: ps)) (hp : p ∈ s) :
    Row ps L n (a*(p-1)) (b*p) (s.erase p) := by
  refine ⟨h.toFits.peel hp, h.cover.take, ?_⟩
  intro x hx
  have hne : x ≠ p := by rintro rfl; exact hc.not_mem_tail hx
  rw [Finset.mem_erase, and_iff_right hne]
  exact h.mem _ (List.mem_cons_of_mem p hx)

theorem Fits.joint (h : Fits L a b s) (h' : Fits L c d t) (hd : Disjoint s t) :
    Fits (L*L) (a*c) (b*d) (s ∪ t) := by
  have e : (b*d) * den (s ∪ t) = b * den s * (d * den t) := by
    simp only [den, Finset.prod_union hd]
    ac_rfl
  constructor
  · rw [e]
    exact Nat.mul_le_mul h.size h'.size
  · rw [e]
    calc
      _ = a * num s * (c * num t) := by
        simp only [num, Finset.prod_union hd]
        ac_rfl
      _ ≤ _ := Nat.mul_le_mul h.score h'.score

theorem Covered.union (h : Covered ps s) (h' : Covered ps t) : Covered ps (s ∪ t) := by
  intro x hx
  exact (Finset.mem_union.mp hx).elim (h x) (h' x)

theorem Fits.accept (h : Fits L a b s) (hc : Clean ps) (hs : Covered ps s) (fuel : ℕ) :
    (window L fuel ps 1 1).accept a b = true :=
  window_ok fuel hc hs (by decide) (by simpa only [Nat.mul_one] using h)

/-- No false negative in final trial division. -/
theorem trial_ok (hc : Clean ps) (h : Row ps L n a b s) :
    trial n (tables L ps) a b = true := by
  induction ps generalizing a b s with
  | nil => rfl
  | cons p ps ih =>
    rw [tables, trial]
    split
    · rfl
    rw [if_pos (h.toFits.accept hc h.cover 32)]
    have e : p ∈ s ↔ n % p = 0 :=
      (h.mem _ List.mem_cons_self).trans Nat.dvd_iff_mod_eq_zero
    split
    · exact ih hc.next (h.take hc (e.mpr (by assumption)))
    · exact ih hc.next (h.skip (mt e.mp (by assumption)))

end MarkerSearch
