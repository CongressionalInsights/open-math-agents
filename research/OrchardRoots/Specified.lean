import DistinctFrame

/-!
# A curve at any specified endpoint, even when unrelated cubics are present
-/

namespace OrchardRoots.Local
open Motion Web OrchardRoots.Cross Finset MvPolynomial
open scoped Classical
noncomputable section

theorem specified_endpoint (ι : Type) [Fintype ι] (k C : ℕ)
    (i j l : ι) (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l)
    (hk : 0 < k) (hc : 0 < C) (m : k+3 ≤ Fintype.card ι) :
    ∃ D B N : ℕ, 0 < B ∧ ∀ {I : Type} {n : ℕ} {A : Finset P} {S : Finset I}
      {x z : I → ι → P} {y : I → P} {s : I → ι → ℝ},
      N ≤ n → A.card ≤ n → Capped A k → Table A S x z y s →
      n^2 ≤ C*S.card → Held S (fun a => x a i) n B D := by
  obtain ⟨d,B,N,bp,either⟩ := endpoint_or_pivot ι k C i j l ij il jl hk hc m
  obtain ⟨D,uniform⟩ := off_guide (2*k+12) k hk i j l ij il jl
  let r := 2*k+12+1
  let R := price B r
  refine ⟨max d (6+D),max B (R*2^(6+D)),max (N+1) (2*R*r),bp.trans_le (le_max_left ..),?_⟩
  intro I n A S x z y s hn an cap o mass
  rcases either (by omega : N ≤ n) an cap o mass with h|⟨G,gd,T,ts,dt,reg⟩
  · exact h.enlarge (le_max_left ..) (le_max_left ..)
  obtain ⟨b,Y,U,ut,du,frame⟩ := many_distinct (o.sub ts) i an (by omega) dt G reg r (le_of_max_le_right hn)
  obtain ⟨F,nf,fd,van⟩ := uniform G gd b
  have gn : G ≠ 0 := by
    obtain ⟨a,ha⟩ := dense_nonempty (by omega : 0 < n) dt
    intro e
    exact (reg a ha).2 (by simp [e,mark,value])
  have all (a : I) (ha : a ∈ U) : value (G*F) (x a i) = 0 := by
    obtain ⟨fr,sub,size⟩ := frame a ha
    by_cases hz : value G (x a i) = 0
    · exact value_of_dvd (dvd_mul_right ..) hz
    have many : 2*k+12 < (univ.image (Y (x a))).card := by
      rw [size]; exact Nat.lt_succ_self _
    exact value_of_dvd (dvd_mul_left ..)
      (van _ _ fr ⟨cap_subset cap sub,many,hz⟩)
  have small : (G*F).totalDegree ≤ 6+D := (totalDegree_mul ..).trans (Nat.add_le_add gd fd)
  obtain ⟨H,hd,V,vu,dv,good⟩ := regularize (fun a => x a i) (6+D) (mul_ne_zero gn nf) small all
  refine ⟨H,hd.trans (le_max_right ..),V,vu.trans (ut.trans ts),?_,good⟩
  calc
    _ ≤ R*(2^(6+D)*V.card) := du.trans (Nat.mul_le_mul_left _ dv)
    _ = R*2^(6+D)*V.card := (mul_assoc ..).symm
    _ ≤ _ := Nat.mul_le_mul_right _ (le_max_right ..)

end
end OrchardRoots.Local

#print axioms OrchardRoots.Local.specified_endpoint
