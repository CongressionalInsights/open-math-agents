import PlaneRank

/-!
# A plane intersection bound by counting independent conditions
-/

namespace OrchardRoots.Cross
open Motion Web Finset MvPolynomial
open scoped Classical
noncomputable section


variable {f g : Curve} {S : Finset P}

def times (f : Curve) (d m : ℕ) (h : f.totalDegree + d ≤ m) : space d →ₗ[ℝ] space m :=
  LinearMap.codRestrict (space m)
    ((LinearMap.mul ℝ _ f).comp (space d).subtype) fun u =>
      (mem_restrictTotalDegree ..).mpr ((totalDegree_mul f u.val).trans
        ((Nat.add_le_add_left ((mem_restrictTotalDegree ..).mp u.2) _).trans h))

abbrev Coeffs (f g : Curve) (n : ℕ) :=
  space (n+g.totalDegree) × space (n+f.totalDegree)

def difference (f g : Curve) (n : ℕ) : Coeffs f g n →ₗ[ℝ] space (n+f.totalDegree+g.totalDegree) :=
  (times f _ _ (by omega)).comp (LinearMap.fst ..) -
    (times g _ _ (by omega)).comp (LinearMap.snd ..)

def multiples (f g : Curve) (n : ℕ) : space n →ₗ[ℝ] Coeffs f g n :=
  (times g _ _ (by omega)).prod (times f _ _ (by omega))

lemma ker_le (hf : Irreducible f) (bad : ¬ f ∣ g) (n : ℕ) :
    LinearMap.ker (difference f g n) ≤ LinearMap.range (multiples f g n) := by
  rintro ⟨u,v⟩ h
  change difference f g n (u,v) = 0 at h
  have eq : f * u.val = g * v.val := sub_eq_zero.mp (congrArg Subtype.val h)
  obtain ⟨w,hw⟩ := (hf.prime.dvd_or_dvd (show f ∣ g * v.val from ⟨_,eq.symm⟩)).resolve_left bad
  have b : w.totalDegree ≤ n := by
    by_cases nw : w = 0
    · simp [nw]
    have le := (mem_restrictTotalDegree ..).mp v.2
    rw [hw,totalDegree_mul_of_isDomain hf.ne_zero nw] at le
    omega
  refine ⟨⟨w,(mem_restrictTotalDegree ..).mpr b⟩,Prod.ext (Subtype.ext ?_) (Subtype.ext hw.symm)⟩
  change g * w = u.val
  apply mul_left_cancel₀ hf.ne_zero
  rw [eq,hw,mul_left_comm]

lemma range_le (F : ∀ p ∈ S, value f p = 0) (G : ∀ p ∈ S, value g p = 0) (n : ℕ) :
    LinearMap.range (difference f g n) ≤ LinearMap.ker (planeEval S _) := by
  rintro _ ⟨⟨u,v⟩,rfl⟩
  rw [LinearMap.mem_ker]
  ext a
  rw [planeEval_val]
  change value (f * u.val - g * v.val) a.val = 0
  simp only [value,map_sub,map_mul,show eval (atPt a.val) f = 0 from F _ a.2,
    show eval (atPt a.val) g = 0 from G _ a.2,zero_mul,sub_zero]

/-- The bound counts distinct common real points of any two curves when
the first equation is irreducible and does not divide the second. -/
theorem bezout (hf : Irreducible f) (bad : ¬ f ∣ g)
    (F : ∀ p ∈ S, value f p = 0) (G : ∀ p ∈ S, value g p = 0) :
    S.card ≤ f.totalDegree * g.totalDegree := by
  let n := S.card
  let d := n + f.totalDegree + g.totalDegree
  have a := (difference f g n).finrank_range_add_finrank_ker
  rw [show Module.finrank ℝ (Coeffs f g n) = _ from Module.finrank_prod] at a
  have b := (Submodule.finrank_mono (ker_le hf bad n)).trans
    (multiples f g n).finrank_range_le
  have c := Submodule.finrank_mono (range_le F G n)
  have h := (planeEval S d).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (onto (S := S) (d := d) (by unfold d n; omega)),
    finrank_top,Module.finrank_pi,Fintype.card_coe] at h
  have aux :
      Module.finrank ℝ (space (n+g.totalDegree)) + Module.finrank ℝ (space (n+f.totalDegree))
        + S.card ≤ Module.finrank ℝ (space d) + Module.finrank ℝ (space n) := by
    dsimp only [d] at h ⊢
    omega
  have aux' := Nat.mul_le_mul_left 2 aux
  rw [mul_add,mul_add,mul_add,
    dim,dim,dim,dim] at aux'
  unfold d at aux'
  nlinarith only [aux']

end
end OrchardRoots.Cross

#print axioms OrchardRoots.Cross.bezout
