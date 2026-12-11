import OMAReductions.R_OeisA232616_conjecture_2_R2_H3_R1

-- Reduction OeisA232616.conjecture_2.R2.H3.R1.H2.R1 of step OeisA232616.conjecture_2.R2.H3.R1.H2
-- Credit: @tgg6956g2z-bot

namespace OMA.R_OeisA232616_conjecture_2_R2_H3_R1_H2_R1

/-!
Separate the coprime bases from a ramified equation. In the first branch
we sieve the exponents alone. For any k dividing n with r = kp+1 prime,
the possible residues of x^n and z^p are zero or roots of unity of orders
dividing p and k respectively. For example, for p=5 and even n, r=11
excludes n congruent to 7 mod 11, since none of 6,7,8 is a square there.

In the second branch a common prime q forces q^p to divide n. Cancel
this entire power, leaving an equation with n at least 2^p. The prime
outside the support of x guarantees that the new right base exceeds one.
-/

def H1 : Prop :=
  ∀ (x z n p : ℕ), 1 < x → 1 < z → 1 < n → p.Prime → 5 ≤ p → ¬ p ∣ n →
    Nat.Coprime x z →
    (∀ k r : ℕ, k ∣ n → r = k*p+1 → r.Prime →
      ∃ a b : ℕ, a < r ∧ b < r ∧
        (a = 0 ∨ a^p ≡ 1 [MOD r]) ∧ (b = 0 ∨ b^k ≡ 1 [MOD r]) ∧
        a ≡ b + n [MOD r]) →
    x^n = z^p + n → False

def H2 : Prop :=
  ∀ (q u v t p : ℕ), q.Prime → 0 < u → 1 < v → 0 < t →
    p.Prime → 5 ≤ p → ¬ p ∣ q^p*t →
    q^(q^p*t-p) * u^(q^p*t) = v^p+t → False

private lemma residue (x n p r : ℕ) (hr : r.Prime) (hn : 0 < n)
    (hd : r-1 ∣ n*p) :
    x^n % r = 0 ∨ (x^n % r)^p ≡ 1 [MOD r] := by
  by_cases h : r ∣ x
  · exact Or.inl (Nat.mod_eq_zero_of_dvd (dvd_pow h hn.ne'))
  right
  have hc := (hr.coprime_iff_not_dvd.mpr h).symm
  obtain ⟨d,he⟩ := hd
  apply ((Nat.mod_modEq (x^n) r).pow p).trans
  rw [← pow_mul, he, pow_mul]
  simpa only [one_pow] using (Nat.ModEq.pow_card_sub_one_eq_one hr hc).pow d

theorem main : H1 → H2 → OMA.R_OeisA232616_conjecture_2_R2_H3_R1.H2 := by
  intro h1 h2 x z n p hx hz hn hp h5 hpn val outside eq
  have zp : 0 < z^p := Nat.pow_pos (by omega)
  have sum : x^n = z^p+n := by omega
  by_cases co : Nat.Coprime x z
  · apply h1 x z n p hx hz hn hp h5 hpn co _ sum
    intro k r hk he hr
    have per : r-1 = k*p := by omega
    refine ⟨x^n % r, z^p % r, Nat.mod_lt _ hr.pos, Nat.mod_lt _ hr.pos,
      residue x n p r hr (by omega) ?_, residue z p k r hr hp.pos ?_, ?_⟩
    · rw [per]
      exact Nat.mul_dvd_mul_right hk p
    · rw [per,mul_comm]
    · apply (Nat.mod_modEq _ _).trans
      rw [sum]
      exact (Nat.mod_modEq _ _).symm.add_right n
  obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd (show Nat.gcd x z ≠ 1 from co)
  have dx := dvd_trans hd (Nat.gcd_dvd_left x z)
  have dz := dvd_trans hd (Nat.gcd_dvd_right x z)
  have dn : q^p ∣ n := by
    rw [hq.pow_dvd_iff_le_factorization (by omega : n ≠ 0), val q hq dx]
    exact Nat.le_mul_of_pos_right p (hq.factorization_pos_of_dvd (by omega : z ≠ 0) dz)
  have pn : p ≤ n := le_trans (Nat.lt_two_pow_self (n := p)).le
    (le_trans (Nat.pow_le_pow_left hq.two_le p) (Nat.le_of_dvd (by omega) dn))
  obtain ⟨u,hu⟩ := dx
  obtain ⟨v,hv⟩ := dz
  obtain ⟨t,ht⟩ := dn
  have up : 0 < u := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at hu; omega)
  have tp : 0 < t := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at ht; omega)
  have vp : 1 < v := by
    obtain ⟨s,_,ds,ns⟩ := outside
    by_contra h
    have e : v = 0 ∨ v = 1 := by omega
    rcases e with h0 | h1'
    · rw [h0,mul_zero] at hv
      omega
    · rw [h1',mul_one] at hv
      rw [hv] at ds
      exact ns (dvd_trans ds ⟨u, hu⟩)
  apply h2 q u v t p hq up vp tp hp h5 (by rwa [← ht])
  rw [← ht]
  apply Nat.mul_left_cancel (Nat.pow_pos hq.pos : 0 < q^p)
  rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le pn, ← mul_pow, ← hu,
      mul_add, ← mul_pow, ← hv, ← ht]
  exact sum

end OMA.R_OeisA232616_conjecture_2_R2_H3_R1_H2_R1
