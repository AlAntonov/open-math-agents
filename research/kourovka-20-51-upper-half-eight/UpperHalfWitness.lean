import UpperHalfDistribution
import UpperHalfSieve

namespace Kourovka2051

open Distribution

/-- End of the sieve argument, for the actual primes in the upper half.
    Both cutoffs are expressed with integer arithmetic to avoid rounding losses. -/
theorem eight_of_positive_upper_half_sieve {X t z : ℕ} (hX : 1<X)
    (ht : t.Prime) (ht3 : 3<t) (htX : t≤2*X) (hz : X^23≤z^100)
    (P : Finset ℕ) (mass : ℝ)
    (hP : ∀ p∈P, p.Prime ∧ p<t ∧ t<2*p)
    (hpos : 0 < (quadraticSieve t z P mass).siftedSum) :
    ∃ p : ℕ, p.Prime ∧ t<2*p ∧ p<t ∧ (1+p*(t-p)).primeFactorsList.length≤8 := by
  obtain ⟨p,hp,hr⟩ := rough_witness_of_positive_sieve t z P mass ht ht3
    (fun p hp => (hP p hp).2.1.le) hpos
  obtain ⟨hprime,hlt,hhalf⟩ := hP p hp
  exact ⟨p,hprime,hhalf,hlt,UpperHalf.eight_factors hX htX hlt hhalf
    (fun r hpr hd => hz.trans (Nat.pow_le_pow_left (hr r hpr hd) 100))⟩

end Kourovka2051

#print axioms Kourovka2051.eight_of_positive_upper_half_sieve
