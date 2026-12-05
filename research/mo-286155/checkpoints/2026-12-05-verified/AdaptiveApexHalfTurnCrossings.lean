import AdaptiveApexHalfTurnSector
import AdaptiveApexHalfTurnLandings

namespace OMA.S_mo_286155.AdaptiveApex

/-- All landings have uniform clearance for a sufficiently large left
tilt. The reflection count comes from the rotation orbit. -/
theorem near_half_turn_crossings_of_first_landing_certificate {k x y phase radius height : ℝ} (large : 24≤k)
    (sector : k+6≤k*phase) (phaseHi : phase≤9*k/50)
    (rPos : 0≤radius) (clearance : radius*(57*k/25)<k*phase-(17/20)*k-6)
    (xLo : -1≤x) (xHi : x≤57/10) (left : 0<x+k*y) (yLo : 0<y) (yHi : y<1)
    (firstLanding : HalfTurnFirstLandingCertificate k x y phase)
    (radial : (19*k/20)^2+(phase+14/5)^2≤(k+x)^2)
    (heightNonneg : 0≤height)
    (heightBound : height≤(turn (pairCos k) (pairSin k) (k+x,y-1)).2)
    (firstNear : HalfTurnFirstNearMarginAtHeight k phase height) :
    ∃ n : ℕ, 2≤n ∧
      let z := turnSteps (pairCos k) (pairSin k) (k+x,y-1) n
      (-(k+6)≤z.1 ∧ z.1≤-19*k/20 ∧ phase+3/20≤z.2 ∧ z.2≤phase+14/5) ∧
      CrossingBoundsAt k radius (k,-1) z n := by
  dsimp only
  let A : Point := (k,-1)
  let c := pairCos k
  let s := pairSin k
  let v : Point := (k+x,y-1)
  let U := turnSteps c s v
  let C := turnSteps c s (1,0)
  let P := turnSteps c s (k,1)
  have unit : c*c+s*s=1 := pair_unit k
  obtain ⟨n,nMin,positive,bounds⟩ := near_half_turn_approach_of_radius
    large sector phaseHi xLo xHi yLo yHi radial
  obtain ⟨aU,edges⟩ := sector_of_orbit_in_wedge large left yHi nMin positive
  let z := U n
  let last := n-1
  let Tc (i : ℕ) := crossingParameter A z (C i)
  let Tp (i : ℕ) := crossingParameter A z (P i)
  let atT (t : ℝ) := blend A z t
  let sqT (t : ℝ) := dot (atT t) (atT t)
  have endEq : last+1=n := by dsimp [last]; omega
  have lastLt : last<n := by omega
  have kPos : 0<k := by linarith only [large]
  have aNorm : dot A A=k*k+1 := by dsimp [A,dot]; ring
  let a' := turnSteps c (-s) A last
  let src' := U 1
  have backA : turnSteps c s a' last=A := undo_turns unit A last
  have backS : turnSteps c s src' last=z := by
    have back := turns_add c s v 1 last
    simpa only [src',U,z,show 1+last=n by omega] using back
  have areaLeft {e : Point} :
      orientedArea A (turnSteps c s e last)=orientedArea a' e := by
    rw [←area_turns unit a' e last,backA]
  have areaRight {e : Point} :
      orientedArea (turnSteps c s e last) z=orientedArea e src' := by
    rw [←area_turns unit e src' last,backS]
  have areaMiddle : orientedArea A z=orientedArea a' src' := by
    rw [←area_turns unit a' src' last,backA,backS]
  obtain ⟨firstLeftBound,firstNearBound⟩ := near_half_turn_first_landings_of_certificate
    large xLo xHi left yLo yHi sector firstLanding heightNonneg heightBound firstNear (by omega : 0<n) bounds
  let a₀ := turnSteps c (-s) A n
  have baseA : turnSteps c s a₀ n=A := undo_turns unit A n
  have areaBase : orientedArea A z=orientedArea a₀ v := by
    rw [←area_turns unit a₀ v n,baseA]
  have edgeImage : turn c s A=(k,1) := by
    have den := (AcuteCapRates.denom_pos k).ne'
    apply Prod.ext <;> dsimp [A,c,s,turn,pairCos,pairSin] <;> field_simp [den] <;> ring
  have farEdge : P last = turnSteps c s A n := by
    simpa only [edgeImage,endEq,P] using turns_from_first c s A last
  have firstP : sqT (Tp last)<k*k+1 := by
    obtain ⟨_,_,leftP,rightP,_,_⟩ := edges last lastLt
    have baseLeft : orientedArea A (P last)=orientedArea a₀ A := by
      rw [farEdge,←area_turns unit a₀ A n,baseA]
    have baseRight : orientedArea (P last) z=orientedArea A v := by
      rw [farEdge,←area_turns unit A v n]
    have order : orientedArea A z/(orientedArea A (P last)+orientedArea (P last) z)<1 := by
      rw [baseLeft,baseRight,areaBase]
      apply radial_crossing_below (baseLeft ▸ leftP) (baseRight ▸ rightP)
      change orientedArea (a₀.1-1*k,a₀.2-1*(-1)) (k+x-1*k,y-1-1*(-1))<0
      have simplify : (k+x-1*k,y-1-1*(-1))=(x,y) := by
        apply Prod.ext <;> dsimp <;> ring
      rw [simplify]
      simpa only [one_mul,sub_neg_eq_add] using firstLeftBound
    have norm : dot (P last) (P last)=k*k+1 :=
      (turns_preserve_squared_radius unit (k,1) last).trans (by simp [dot])
    exact radial_crossing_squared_lt aU leftP rightP (by rw [norm]; nlinarith only [sq_nonneg k])
      (by rw [norm]; ring) order
  have firstC : sqT (Tc last)<(k-1/3)^2 := by
    obtain ⟨leftC,rightC,_,_,_,_⟩ := edges last lastLt
    have order : orientedArea A z/(orientedArea A (C last)+orientedArea (C last) z)<k-1/3 := by
      dsimp only [C]
      rw [areaLeft,areaRight,areaMiddle]
      apply radial_crossing_below
      · exact areaLeft ▸ leftC
      · exact areaRight ▸ rightC
      · simpa [orientedArea,a',src',A,U,v,c,s,turnSteps] using firstNearBound
    have norm : dot (C last) (C last)=1 :=
      (turns_preserve_squared_radius unit (1,0) last).trans (by norm_num [dot])
    exact radial_crossing_squared_lt aU leftC rightC (norm ▸ zero_lt_one) (by rw [norm,mul_one,pow_two]) order
  have lastC : sqT (Tc 0)<(k-1/3)^2 := by
    obtain ⟨aC,Cz,_,_,_,_⟩ := edges 0 (by omega)
    exact radial_crossing_squared_lt aU aC Cz (by norm_num [C,turnSteps,dot])
      (by simp [C,turnSteps,dot,pow_two]) (last_near_below_offset_of_small_bound (by linarith only [large])
        (by linarith only [bounds.2.1,large]) (positive n (by omega) le_rfl).1
        (by linarith only [bounds.2.2.2,phaseHi,large]))
  refine ⟨n,nMin,bounds, crossing_bounds_of_endpoint_margins (by omega) ⟨aU,edges⟩
    firstP firstC lastC aNorm.le ?_⟩
  intro t _ _
  have phaseLo : 1≤phase := by
    apply le_of_mul_le_mul_left _ kPos
    linarith only [sector]
  exact near_half_turn_chord_radius_in_sector large bounds.1 bounds.2.1
    phaseLo phaseHi bounds.2.2.1 bounds.2.2.2 rPos clearance t

theorem near_half_turn_crossings_at_height {k x y phase radius height : ℝ} (large : 24≤k)
    (sector : k+6≤k*phase) (phaseHi : phase≤9*k/50)
    (rPos : 0≤radius) (clearance : radius*(57*k/25)<k*phase-(17/20)*k-6)
    (xLo : -1≤x) (xHi : x≤57/10) (left : 0<x+k*y) (yLo : 0<y) (yHi : y<1)
    (firstLanding : HalfTurnFirstLandingMarginAt k x y phase)
    (radial : (19*k/20)^2+(phase+14/5)^2≤(k+x)^2)
    (heightNonneg : 0≤height)
    (heightBound : height≤(turn (pairCos k) (pairSin k) (k+x,y-1)).2)
    (firstNear : HalfTurnFirstNearMarginAtHeight k phase height) :
    ∃ n : ℕ, 2≤n ∧
      let z := turnSteps (pairCos k) (pairSin k) (k+x,y-1) n
      (-(k+6)≤z.1 ∧ z.1≤-19*k/20 ∧ phase+3/20≤z.2 ∧ z.2≤phase+14/5) ∧
      CrossingBoundsAt k radius (k,-1) z n := by
  exact near_half_turn_crossings_of_first_landing_certificate large sector phaseHi
    rPos clearance xLo xHi left yLo yHi
    (first_landing_certificate_of_margin large xHi yLo yHi firstLanding) radial
    heightNonneg heightBound firstNear

theorem near_half_turn_crossings_in_wedge {k x y phase radius : ℝ} (large : 24≤k)
    (sector : k+6≤k*phase) (phaseHi : phase≤9*k/50)
    (rPos : 0≤radius) (clearance : radius*(57*k/25)<k*phase-(17/20)*k-6)
    (xLo : -(1/16)≤x) (xHi : x≤57/10) (left : 0<x+k*y) (yLo : 0<y) (yHi : y<1)
    (firstLanding : HalfTurnFirstLandingMarginAt k x y phase)
    (firstNear : HalfTurnFirstNearMargin k y phase) :
    ∃ n : ℕ, 2≤n ∧
      let z := turnSteps (pairCos k) (pairSin k) (k+x,y-1) n
      (-(k+6)≤z.1 ∧ z.1≤-19*k/20 ∧ phase+3/20≤z.2 ∧ z.2≤phase+14/5) ∧
      CrossingBoundsAt k radius (k,-1) z n := by
  exact near_half_turn_crossings_at_height large sector phaseHi rPos clearance
    (by linarith only [xLo]) xHi left yLo yHi firstLanding
    (near_half_turn_radius_of_narrow_source large sector phaseHi xLo)
    (by linarith only [yLo]) (first_rotated_source_height_narrow large xLo xHi yLo yHi) firstNear

theorem near_half_turn_crossings_in_sector {k x y phase radius : ℝ} (large : 24≤k)
    (sector : k+6≤k*phase) (phaseHi : phase≤9*k/50)
    (rPos : 0≤radius) (clearance : radius*(57*k/25)<k*phase-(17/20)*k-6)
    (xLo : 0≤x) (xHi : x≤57/10) (yLo : 0<y) (yHi : y<1)
    (firstLanding : HalfTurnFirstLandingMarginAt k x y phase)
    (firstNear : HalfTurnFirstNearMargin k y phase) :
    ∃ n : ℕ, 2≤n ∧
      let z := turnSteps (pairCos k) (pairSin k) (k+x,y-1) n
      (-(k+6)≤z.1 ∧ z.1≤-19*k/20 ∧ phase+3/20≤z.2 ∧ z.2≤phase+14/5) ∧
      CrossingBoundsAt k radius (k,-1) z n := by
  have h := mul_pos (show 0<k by linarith only [large]) yLo
  exact near_half_turn_crossings_in_wedge large sector phaseHi rPos clearance
    (by linarith only [xLo]) xHi (by linarith only [xLo,h]) yLo yHi firstLanding firstNear

theorem near_half_turn_crossings_at_phase {k x y phase radius : ℝ} (large : 24≤k)
    (phaseLo : 4≤phase) (phaseHi : phase≤9*k/50)
    (rPos : 0≤radius) (clearance : radius*(57*k/25)<k*phase-(17/20)*k-6)
    (xLo : 0≤x) (xHi : x≤57/10) (yLo : 0<y) (yHi : y<1)
    (firstLanding : HalfTurnFirstLandingMarginAt k x y phase)
    (firstNear : HalfTurnFirstNearMargin k y phase) :
    ∃ n : ℕ, 2≤n ∧
      let z := turnSteps (pairCos k) (pairSin k) (k+x,y-1) n
      (-(k+6)≤z.1 ∧ z.1≤-19*k/20 ∧ phase+3/20≤z.2 ∧ z.2≤phase+14/5) ∧
      CrossingBoundsAt k radius (k,-1) z n := by
  have bound := mul_le_mul_of_nonneg_left phaseLo (show 0≤k by linarith only [large])
  exact near_half_turn_crossings_in_sector large (by linarith only [bound,large])
    phaseHi rPos clearance xLo xHi yLo yHi firstLanding firstNear

theorem near_half_turn_crossings {k x y : ℝ} (large : 24≤k)
    (xLo : 1≤x) (xHi : x≤57/10) (yLo : 71/100≤y) (yHi : y<1)
    (firstLanding : HalfTurnFirstLandingMargin k y) :
    ∃ n : ℕ, 2≤n ∧
      let z := turnSteps (pairCos k) (pairSin k) (k+x,y-1) n
      (-(k+6)≤z.1 ∧ z.1≤-19*k/20 ∧ 9*k/50+3/20≤z.2 ∧ z.2≤9*k/50+14/5) ∧
      CrossingBoundsAt k (halfTurnRadius k) (k,-1) z n := by
  have kPos : 0<k := by linarith only [large]
  have growth := mul_nonneg kPos.le (sub_nonneg.mpr large)
  have firstNear := first_near_margin_of_height kPos large yLo (le_rfl : 9*k/50≤9*k/50)
    (by norm_num) (by norm_num)
  exact near_half_turn_crossings_at_phase large (by linarith only [large]) le_rfl
    (by unfold halfTurnRadius; linarith only [large])
    (by unfold halfTurnRadius; nlinarith only [growth,large])
    (by linarith only [xLo]) xHi (by linarith only [yLo]) yHi
    (first_landing_margin_mono xHi kPos.le (by positivity) firstLanding) firstNear

#print axioms near_half_turn_crossings_of_first_landing_certificate
#print axioms near_half_turn_crossings_at_height
#print axioms near_half_turn_crossings_in_wedge
#print axioms near_half_turn_crossings_in_sector
#print axioms near_half_turn_crossings_at_phase
#print axioms near_half_turn_crossings

end OMA.S_mo_286155.AdaptiveApex
