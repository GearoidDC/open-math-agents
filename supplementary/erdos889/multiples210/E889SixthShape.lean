import E889SophieFactors

/-! The characters at 7, 13, and 19 force sixth powers at two first
offsets for a missing prime 31. -/
namespace Erdos889.SixthOffsets

private def chars : List (ℕ × ℕ) := [(7,1),(13,2),(19,3)]

private theorem cycle (x q a : ℕ) (h : Nat.ModEq q (x^6) 1) :
    Nat.ModEq q (x^(a%6)) (x^a) := by
  have z := ((h.pow (a/6)).mul_left (x^(a%6))).symm
  simpa only [one_pow,mul_one,←pow_mul,←pow_add,Nat.mod_add_div] using z

private def test (y a b c : ℕ) : Bool :=
  chars.all fun z => decide (Nat.ModEq z.1 ((11^z.2)^a*(y^z.2)^b*(31^z.2)^c) ((11*y)^z.2))

private theorem sound {n y a b c : ℕ} (hy : y=1 ∨ y=2)
    (div : 6469693230∣n) (shape : n+11*y=11^a*y^b*31^c) :
    test y (a%6) (b%6) (c%6) = true := by
  unfold test
  rw [List.all_eq_true]
  intro qt mem
  apply decide_eq_true
  have tab : ∀ y ∈ ([1,2] : List ℕ), ∀ z ∈ chars, z.1∣6469693230 ∧
      Nat.ModEq z.1 ((11^z.2)^6) 1 ∧ Nat.ModEq z.1 ((y^z.2)^6) 1 ∧
      Nat.ModEq z.1 ((31^z.2)^6) 1 := by decide +kernel
  obtain ⟨d,h1,h2,h3⟩ := tab y (by simpa using hy) qt mem
  have base := (Nat.modEq_zero_iff_dvd.mpr (d.trans div)).add_right (11*y)
  rw [zero_add,shape] at base
  have h := base.pow qt.2
  rw [mul_pow,mul_pow,pow_right_comm 11,pow_right_comm y,pow_right_comm 31] at h
  exact (((cycle _ _ a h1).mul (cycle _ _ b h2)).mul (cycle _ _ c h3)).trans h

private theorem period_table : ∀ y ∈ ([1,2] : List ℕ), ∀ a b c : Fin 6, test y a b c = true →
    a.val=1 ∧ (y=1 ∨ b.val=1) ∧ c.val=0 := by decide +kernel

theorem sixth_shape {n k : ℕ} (hk : k=11 ∨ k=22) (big : 330<n) (sol : v_l 1 n=1)
    (hit : 31∣n+k) : ∃ z : ℕ, 0<z ∧ 31∣z ∧ n+k=k*z^6 := by
  let y := if k=11 then 1 else 2
  have hk' : k=11*y := by rcases hk with rfl|rfl <;> decide
  have hy : y=1 ∨ y=2 := by rcases hk with rfl|rfl <;> decide
  have div := (Multiples.further_solutions_40 big sol).2.2.1
  have d := (by decide : 223092870∣6469693230).trans div
  have valid : ∀ y ∈ ([1,2] : List ℕ), 0<11*y ∧ 11*y<29 ∧ 11*y∣223092870 ∧
      (11*y).Coprime 31 ∧ ∀ j : Fin 29, j.val.Prime → j.val∣11*y → j.val=11 ∨ j.val=y := by decide
  obtain ⟨pos,lt,ds,cp,fac⟩ := valid y (by simpa using hy)
  rw [hk'] at hit ⊢
  obtain ⟨a,b,c,shape,_,_,_⟩ := PrimeTwentyNine.supported_offset
    (by decide : Nat.Prime 31) (lt.trans (by decide : 29<31)) pos lt d hit
    (dvd_add (ds.trans d) (dvd_refl (11*y))) cp fac sol
  obtain ⟨ra,rb,rc⟩ := period_table y (by simpa using hy) ⟨a%6,Nat.mod_lt _ (by decide)⟩
    ⟨b%6,Nat.mod_lt _ (by decide)⟩ ⟨c%6,Nat.mod_lt _ (by decide)⟩ (sound hy div shape)
  dsimp only at ra rb rc
  let z := 11^(a/6)*y^(b/6)*31^(c/6)
  have group (x t : ℕ) : x^t=x^(t%6)*(x^(t/6))^6 := by
    rw [←pow_mul,←pow_add,show t%6+t/6*6=t by omega]
  have eq : n+11*y=11*y*z^6 := by
    have ry : y^(b%6)=y := by rcases rb with h|h <;> simp [h]
    rw [shape,group 11 a,group y b,group 31 c,ra,ry,rc]
    dsimp only [z]
    rw [mul_pow,mul_pow]
    ring
  refine ⟨z,?_,?_,eq⟩
  · by_contra! zero
    rw [show z=0 by omega] at eq
    omega
  · rw [eq] at hit
    have pr : Nat.Prime 31 := by decide
    rcases pr.dvd_mul.mp hit with dk|dz
    · exact ((Nat.not_le_of_gt (lt.trans (by decide : 29<31))) (Nat.le_of_dvd pos dk)).elim
    · exact pr.dvd_of_dvd_pow dz

end Erdos889.SixthOffsets
#print axioms Erdos889.SixthOffsets.sixth_shape
