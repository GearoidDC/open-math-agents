import E889SixthShape

/-! Factor a sixth power plus one at twice the original offset. The two
cyclotomic factors each contribute a fresh prime. -/
namespace Erdos889.SixthOffsets
open OMA.R_Erdos889_erdos_889_variants_v1_eq_1_finite_R2

private theorem smooth (m : ℕ) (pos : 0 < m)
    (sup : ∀ p : ℕ, p.Prime → p∣m → p=2 ∨ p=37) : ∃ a b : ℕ, m=2^a*37^b := by
  induction m using induction_on_primes with
  | zero => omega
  | one => exact ⟨0,0,by decide⟩
  | prime_mul p t pp ih =>
    obtain ⟨a,b,e⟩ := ih (Nat.pos_of_mul_pos_left pos) (fun q pq d => sup q pq (dvd_mul_of_dvd_right d _))
    rcases sup p pp (dvd_mul_right p t) with rfl|rfl
    · exact ⟨a+1,b,by rw [e,pow_succ]; ring⟩
    · exact ⟨a,b+1,by rw [e,pow_succ]; ring⟩

private theorem cycle12 (q b : ℕ) (h : Nat.ModEq q (37^12) 1) :
    Nat.ModEq q (37^(b%12)) (37^b) := by
  have z := ((h.pow (b/12)).mul_left (37^(b%12))).symm
  simpa only [one_pow,mul_one,←pow_mul,←pow_add,Nat.mod_add_div] using z

theorem left_prime {A : ℕ} (pos : 0<A) (four : A%4≠0) (five : A%5=2) (thirty : A%31=1) :
    ∃ p, Nat.Prime p ∧ p∣A ∧ p≠2 ∧ p≠37 := by
  by_contra! none
  obtain ⟨a,b,h⟩ := smooth _ pos (fun p pp d => by
    by_cases e : p=2
    · exact Or.inl e
    · exact Or.inr (none p pp d e))
  have low : a<2 := by
    by_contra! ha
    exact four (Nat.mod_eq_zero_of_dvd (h ▸ dvd_mul_of_dvd_left (pow_dvd_pow 2 ha) _))
  have tab : ∀ i : Fin 2, ∀ j : Fin 12, (2^i.val*37^j.val)%31=1 → (2^i.val*37^j.val)%5≠2 := by decide
  have x := (cycle12 31 b (by decide)).mul_left (2^a)
  have y := (cycle12 5 b (by decide)).mul_left (2^a)
  rw [←h] at x y
  exact tab ⟨a,low⟩ ⟨b%12,Nat.mod_lt _ (by decide)⟩
    (x.trans (show A ≡ 1 [MOD 31] from thirty)) (y.trans (show A ≡ 2 [MOD 5] from five))

theorem right_prime {w : ℕ} (pos : 0<w) (thirty : (w^2+w+1)%31=1) :
    ∃ q, Nat.Prime q ∧ q∣w^2+w+1 ∧ q≠2 ∧ q≠37 := by
  let B := w^2+w+1
  have odd : B%2=1 := by
    have t : ∀ i : Fin 2, (i.val^2+i.val+1)%2=1 := by decide
    have e := (((Nat.mod_modEq w 2).pow 2).add (Nat.mod_modEq w 2)).add_right 1
    exact e.symm.trans (show ((w%2)^2+w%2+1) ≡ 1 [MOD 2] from t ⟨_,Nat.mod_lt _ (by decide)⟩)
  by_contra! none
  obtain ⟨a,b,h⟩ := smooth B (by dsimp only [B]; omega) (fun p pp d => by
    by_cases e : p=2
    · exact Or.inl e
    · exact Or.inr (none p pp d e))
  have ha : a=0 := by
    by_contra va
    have dv : 2∣B := h ▸ dvd_mul_of_dvd_left (dvd_pow_self 2 va) _
    have := Nat.mod_eq_zero_of_dvd dv
    omega
  rw [ha,pow_zero,one_mul] at h
  have period := cycle12 31 b (by decide)
  rw [←h] at period
  have tab : ∀ i : Fin 12, (37^i.val)%31=1 → i.val%2=0 := by decide
  have even := tab ⟨b%12,Nat.mod_lt _ (by decide)⟩
    (period.trans (show B ≡ 1 [MOD 31] from thirty))
  change (b%12)%2=0 at even
  rw [Nat.mod_mod_of_dvd _ (by decide : 2∣12)] at even
  have s : B=(37^(b/2))^2 := by rw [h,←pow_mul,show b/2*2=b by clear * - even; omega]
  let t := 37^(b/2)
  have eq : w^2+w+1=t^2 := s
  by_cases le : t≤w
  · have := Nat.pow_le_pow_left le 2
    omega
  · have hle : w+1≤t := by omega
    have sq := Nat.pow_le_pow_left hle 2
    nlinarith only [eq,sq,pos]


end Erdos889.SixthOffsets
#print axioms Erdos889.SixthOffsets.left_prime
#print axioms Erdos889.SixthOffsets.right_prime
