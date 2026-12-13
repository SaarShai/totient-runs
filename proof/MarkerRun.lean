import Coverage

namespace MarkerSearch

/-- The only use of native reflection in the proof. -/
theorem searched : hit (FareyMarker.start + 2) primes = false := by
  native_decide

#print axioms searched
end MarkerSearch
