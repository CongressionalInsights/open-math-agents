import FramedRows
import Payload

/-!
# A designated endpoint of a dense family of aligned joins lies on a fixed curve on many records
-/

namespace OrchardRoots.Web
open Motion Finset
open scoped Classical
noncomputable section

theorem endpoint (ι : Type) [Fintype ι] (k C : ℕ)
    (i j l : ι) (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l)
    (hk : 0 < k) (hc : 0 < C) (m : k+3 ≤ Fintype.card ι) :
    ∃ D B K N : ℕ, 0 < B ∧ 0 < K ∧ ∀ {I : Type} {n : ℕ} {A : Finset P} {S : Finset I}
      {x z : I → ι → P} {y : I → P} {s : I → ι → ℝ},
      N ≤ n → A.card ≤ n → Capped A k → avoids A n K 3 → Table A S x z y s →
      n^2 ≤ C*S.card → Held S (fun a => x a i) n B D := by
  obtain ⟨d,B,N,bp,either⟩ := endpoint_or_pivot ι k C i j l ij il jl hk hc m
  obtain ⟨D,uniform⟩ := framed_curve dimQ 6 i j l ij il jl
  let R := price B (dimQ+1)
  have rp : 0 < R := price_pos _ bp
  refine ⟨max d D,max B (R*2^D),2*R,N+1,bp.trans_le (le_max_left ..),by omega,?_⟩
  intro I n A S x z y s hn an cap av o mass
  rcases either (by omega : N ≤ n) an cap o mass with h|⟨G,gd,T,ts,dt,reg⟩
  · exact h.enlarge (le_max_left ..) (le_max_left ..)
  obtain ⟨b,Y,U,ut,du,frame⟩ := choose_pivots (o.sub ts) i an (by omega) dt G reg (dimQ+1) av
  obtain ⟨F,nf,fd,van⟩ := uniform G gd b
  have all (a : I) (ha : a ∈ U) : value F (x a i) = 0 := by
    obtain ⟨fr,rank⟩ := frame a ha
    exact van _ _ fr (by omega)
  obtain ⟨H,hd,V,vu,dv,good⟩ := regularize (fun a => x a i) D nf fd all
  refine ⟨H,hd.trans (le_max_right ..),V,vu.trans (ut.trans ts),?_,good⟩
  calc
    _ ≤ R*(2^D*V.card) := du.trans (Nat.mul_le_mul_left _ dv)
    _ = R*2^D*V.card := (mul_assoc ..).symm
    _ ≤ _ := Nat.mul_le_mul_right _ (le_max_right ..)

end
end OrchardRoots.Web

#print axioms OrchardRoots.Web.endpoint
