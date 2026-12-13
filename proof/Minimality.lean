import MarkerRun

namespace FareyMarker

/-- Exclude every earlier admissible center. -/
theorem noEarlier : NoEarlier :=
  MarkerSearch.exclusion MarkerSearch.searched

theorem minimality (n : ℕ) (positive : 0 < n) (run : ∀ j : ℕ, j < 4 → good (n + j)) :
    start ≤ n :=
  reduction noEarlier n positive run

theorem leastFour : IsLeast {n : ℕ | 0 < n ∧ ∀ j : ℕ, j < 4 → good (n + j)} start := by
  refine ⟨⟨by unfold start; decide, ?_⟩, ?_⟩
  · exact fun j hj => witness j (by omega)
  · exact fun n hn => minimality n hn.1 hn.2

theorem leastFive : IsLeast {n : ℕ | 0 < n ∧ ∀ j : ℕ, j < 5 → good (n + j)} start := by
  refine ⟨⟨by unfold start; decide, witness⟩, ?_⟩
  exact fun n hn => minimality n hn.1 (fun j hj => hn.2 j (by omega))

#print axioms noEarlier
#print axioms minimality
#print axioms leastFour
#print axioms leastFive

end FareyMarker
