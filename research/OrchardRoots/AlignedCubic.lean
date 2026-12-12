import SingleSlot

/-!
# A cubic from a single dense alignment of sufficiently many joins
-/

namespace OrchardRoots.Cross
open Motion Web Finset MvPolynomial
open scoped Classical
noncomputable section


theorem aligned_sparse (ι : Type) [Fintype ι] (k C : ℕ)
    (i j l : ι) (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l)
    (hk : 0 < k) (hc : 0 < C) (m : k+3 ≤ Fintype.card ι) :
    ∃ K N : ℕ, 0 < K ∧ ∀ {I : Type} {A : Finset P} {S : Finset I}
      {x z : I → ι → P} {y : I → P} {s : I → ι → ℝ},
      N ≤ A.card → Green69.AtMostOnLine k A → avoids A A.card K 3 →
      Table A S x z y s → C*S.card < A.card^2 := by
  obtain ⟨d,B,K,N,bp,kp,left⟩ := endpoint ι k (C*k) i j l ij il jl hk (by positivity) m
  obtain ⟨d',B',K',N',_,kp',right⟩ := endpoint ι k B i j l ij il jl hk bp m
  obtain ⟨J,M,_,finish⟩ := no_guides k (max d d') (B'*27) hk
  refine ⟨max (max K K') J,max (max N N') M,by omega,?_⟩
  intro I A S x z y s big cap av o
  by_contra! mass
  have h := capped_of_green cap
  obtain ⟨U,us,le,rev⟩ := thin_reverse h o ij
  have mU : A.card^2 ≤ C*k*U.card :=
    mass.trans ((Nat.mul_le_mul_left _ le).trans_eq (mul_assoc ..).symm)
  obtain ⟨F,df,V,vu,mV,r⟩ :=
    left (by omega) le_rfl h (weaken av (by omega)) (o.sub us) mU
  have hV := o.sub (vu.trans us)
  have revV : ReverseUnique V z y :=
    fun a ha b hb => rev a (vu ha) b (vu hb)
  obtain ⟨G,dg,W,wv,mW,t⟩ :=
    right (by omega) le_rfl h (weaken av (by omega)) (reverse_table hV revV) mV
  have revW : ReverseUnique W z y :=
    fun a ha b hb => revV a (wv ha) b (wv hb)
  obtain ⟨T,tw,mt,L,planar,size,eq⟩ := slot_table cap (hV.sub wv) revW ij
  have mL : A.card^2 ≤ B'*27*L.T.card := by
    rw [size,mul_assoc]
    exact mW.trans (Nat.mul_le_mul_left _ mt)
  refine finish (by omega) planar (weaken av (by omega)) Subset.rfl mL
    (df.trans (le_max_left ..)) (dg.trans (le_max_right ..)) ?_
  intro u hu
  rw [eq] at hu
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
  exact ⟨r _ (wv (tw ha)),t _ (tw ha)⟩

theorem table_cubic (k : ℕ) (hk : 0 < k) (δ : ℝ) (hd : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ {I : Type} {A : Finset P} {S : Finset I}
      {x z : I → Fin (k+3) → P} {y : I → P} {s : I → Fin (k+3) → ℝ},
      N ≤ A.card → Green69.AtMostOnLine k A → Table A S x z y s →
      δ*(A.card:ℝ)^2 ≤ S.card → ∃ T ⊆ A, c * A.card ≤ T.card ∧ Green69.OnCubic T := by
  obtain ⟨C,hc,fromReal⟩ := reciprocal_budget δ hd
  let i : Fin (k+3) := 0
  let j : Fin (k+3) := ⟨1,by omega⟩
  let l : Fin (k+3) := ⟨2,by omega⟩
  obtain ⟨K,N,kp,sparse⟩ := aligned_sparse (Fin (k+3)) k C i j l
    (fun e => (by decide : (0:ℕ) ≠ 1) (congrArg Fin.val e))
    (fun e => (by decide : (0:ℕ) ≠ 2) (congrArg Fin.val e))
    (fun e => (by decide : (1:ℕ) ≠ 2) (congrArg Fin.val e)) hk hc (by simp)
  refine ⟨(K:ℝ)⁻¹,by positivity,N,?_⟩
  intro I A S x z y s big cap o mass
  exact capture_of_failure kp fun av => (sparse big cap av o).not_ge (fromReal _ _ mass)

end
end OrchardRoots.Cross

#print axioms OrchardRoots.Cross.table_cubic
