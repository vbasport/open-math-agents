import ObtuseAdaptiveApex
import AdaptiveApexRegularFan
import ReflectingCornerEscapeFan

namespace OMA.S_mo_286155.AdaptiveApex

open TrapezoidBase MirrorTipConventions MirrorInteriorLeg

private noncomputable def normalize (H : ℝ) (pos : 0<H) : MirrorFrame.Frame :=
  MirrorFrame.aligned (0,0) (1/H,0)
    (fun eq => (one_div_pos.mpr pos).ne' (congrArg Prod.fst eq))

private theorem scaled_point (H : ℝ) (pos : 0<H) (z : Point) :
    (normalize H pos).point z=(z.1/H,z.2/H) := by
  apply Prod.ext <;>
    simp [normalize,MirrorFrame.aligned,MirrorFrame.Frame.point,
      MirrorFrame.Frame.vector,div_eq_mul_inv,mul_comm]

noncomputable abbrev normalizationFrame := normalize

theorem normalized_point (H : ℝ) (pos : 0<H) (z : Point) :
    (normalizationFrame H pos).point z=(z.1/H,z.2/H) :=
  scaled_point H pos z

private theorem scaled_side {H : ℝ} (pos : 0<H) {m : Mirror} {p : ℝ}
    (line : side m p 0) : side ((normalize H pos).mirror m) p 0 := by
  change ((normalize H pos).point m.startPoint).1=p*((normalize H pos).point m.startPoint).2+0 ∧
    ((normalize H pos).point m.endPoint).1=p*((normalize H pos).point m.endPoint).2+0
  rw [scaled_point,scaled_point]
  constructor
  · dsimp only
    rw [line.1,add_zero,add_zero,mul_div_assoc]
  · dsimp only
    rw [line.2,add_zero,add_zero,mul_div_assoc]

private theorem scaled_base {H : ℝ} (pos : 0<H) {m : Mirror} {a : ℝ}
    (line : base m a) : base ((normalize H pos).mirror m) (a/H) := by
  change ((normalize H pos).point m.startPoint).2=a/H ∧
    ((normalize H pos).point m.endPoint).2=a/H
  rw [scaled_point,scaled_point]
  exact ⟨congrArg (fun x : ℝ => x/H) line.1,congrArg (fun x : ℝ => x/H) line.2⟩

/-- An escape certificate for the normalized layout transports to
the original scale, including at reflecting endpoints. -/
theorem escape_of_normalized_layout {ms : Fin 4 → Mirror} {p q H K x y : ℝ}
    (geo : Layout ms p q H K) (hPos : 0<H)
    (normalizedEscape : let scene (i : Fin 4) := (normalizationFrame H hPos).mirror (ms i)
      Layout scene p q 1 (K/H) →
      ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips scene ⟨(x/H,y/H),v⟩) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  let frame := normalize H hPos
  let scene (i : Fin 4) := frame.mirror (ms i)
  have near : base (scene 2) 1 := by
    simpa [scene,frame,hPos.ne'] using scaled_base hPos geo.near
  have mapped : Layout scene p q 1 (K/H) :=
    ⟨scaled_side hPos geo.left,scaled_side hPos geo.right,near,scaled_base hPos geo.far,
      (lt_div_iff₀ hPos).mpr (by simpa using geo.heights)⟩
  obtain ⟨w,moving,escapes⟩ := normalizedEscape mapped
  obtain ⟨v,velocity⟩ := MirrorFrame.vector_surj frame w
  refine ⟨v,(MirrorFrame.vector_ne_zero_iff frame v).mp (by rwa [velocity]),?_⟩
  apply (MirrorTipFrame.map_tip_escape_iff frame ms ⟨(x,y),v⟩).mp
  have mappedRay : frame.ray ⟨(x,y),v⟩=(⟨(x/H,y/H),w⟩ : Ray) := by
    change (⟨frame.point (x,y),frame.vector v⟩ : Ray)=_
    rw [velocity,show frame.point (x,y)=(x/H,y/H) from scaled_point H hPos (x,y)]
  rwa [mappedRay]

private theorem escape_scaled_of_normalized {ms : Fin 4 → Mirror} {p q H K x y : ℝ}
    (geo : Layout ms p q H K) (Hpos : 0<H)
    (right : x<q*y) (apex : (0,0)∈(ms 0).closedSegment)
    (normalizedEscape : ∀ {scene : Fin 4 → Mirror},
      Layout scene p q 1 (K/H) →
      x/H<q*(y/H) → (0,0)∈(scene 0).closedSegment →
      ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips scene ⟨(x/H,y/H),v⟩) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  apply escape_of_normalized_layout geo Hpos
  intro scene mapped
  let frame := normalize H Hpos
  have inside : x/H<q*(y/H) := by rw [←mul_div_assoc]; exact div_lt_div_of_pos_right right Hpos
  have corner : (0,0)∈(scene 0).closedSegment := by
    have transports := (MirrorFrame.map_closedSegment frame ((0,0):Point) (ms 0)).mpr apex
    simpa [scene,frame,scaled_point] using transports
  exact normalizedEscape mapped inside corner

private theorem normalize_old_coverage {p H K x y : ℝ} (pos : 0<H)
    (coverage : K≤2*H ∨ x+p*(H-y)≤(p/3+11/24)*H) :
    K/H≤2 ∨ x/H+p*(1-y/H)≤p/3+11/24 := by
  rcases coverage with a | b
  · exact Or.inl ((div_le_iff₀ pos).mpr a)
  · right
    rw [show x/H+p*(1-y/H)=(x+p*(H-y))/H by field_simp [pos.ne']]
    exact (div_le_iff₀ pos).mpr b

/-- The six-band result at any positive near-mirror height. -/
theorem escape_in_scaled_bands {ms : Fin 4 → Mirror} {p q H K x y : ℝ}
    (geo : Layout ms p q H K) (Hpos : 0<H)
    (band : InBands p) (qPos : 0<q) (qHi : q≤1)
    (wide : 1+p*q≤0)
    (coverage : K≤2*H ∨ x+p*(H-y)≤(p/3+11/24)*H)
    (source : sources.contains (x/H) (y/H)) (right : x<q*y)
    (apex : (0,0)∈(ms 0).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  exact escape_scaled_of_normalized geo Hpos right apex (fun mapped inside corner =>
    escape_in_bands mapped band qPos qHi wide (normalize_old_coverage Hpos coverage) source inside corner)

/-- A uniform unbounded range of left tilts at any positive near height. -/
theorem escape_large_tilt_scaled {ms : Fin 4 → Mirror} {k q H K x y : ℝ}
    (geo : Layout ms (-k) q H K) (Hpos : 0<H)
    (large : 35≤k) (qPos : 0<q) (qHi : q≤1) (wide : 1+(-k)*q≤0)
    (coverage : K≤2*H ∨ x+(-k)*(H-y)≤((-k)/3+11/24)*H)
    (source : sources.contains (x/H) (y/H)) (right : x<q*y)
    (apex : (0,0)∈(ms 0).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  exact escape_scaled_of_normalized geo Hpos right apex (fun mapped inside corner =>
    escape_large_tilt mapped large qPos qHi wide (normalize_old_coverage Hpos coverage) source inside corner)

/-- The large-tilt escape for any source in the right half of the
triangle, under the stated far-height or source-margin condition. -/
theorem escape_large_tilt_scaled_right_sources {ms : Fin 4 → Mirror} {k q H K x y : ℝ}
    (geo : Layout ms (-k) q H K) (Hpos : 0<H)
    (large : 35≤k) (qPos : 0<q) (qHi : q≤1) (wide : 1+(-k)*q≤0)
    (coverage : K≤H+2*(H-y) ∨ x+(-k)*(H-y)≤((-k)/3+2/3)*H)
    (xLo : 0≤x) (yLo : 0<y) (yHi : y<H) (right : x<q*y)
    (apex : (0,0)∈(ms 0).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  have covers : K/H≤1+2*(1-y/H) ∨ x/H+(-k)*(1-y/H)≤(-k)/3+2/3 := by
    rcases coverage with a | b
    · left
      have formula : 1+2*(1-y/H)=(H+2*(H-y))/H := by field_simp [Hpos.ne']
      rw [formula]
      exact div_le_div_of_nonneg_right a Hpos.le
    · right
      rw [show x/H+(-k)*(1-y/H)=(x+(-k)*(H-y))/H by field_simp [Hpos.ne']]
      exact (div_le_iff₀ Hpos).mpr b
  exact escape_scaled_of_normalized geo Hpos right apex (fun mapped inside corner =>
    escape_large_tilt_right_sources mapped large qPos qHi wide covers
      (div_nonneg xLo Hpos.le) (div_pos yLo Hpos) ((div_lt_one Hpos).mpr yHi) inside corner)

/-- Every source in the lower two thirds of the right half escapes
for arbitrary far-mirror height and arbitrary segment lengths. -/
theorem escape_large_tilt_lower_right {ms : Fin 4 → Mirror} {k q H K x y : ℝ}
    (geo : Layout ms (-k) q H K) (Hpos : 0<H)
    (large : 35≤k) (qPos : 0<q) (qHi : q≤1) (wide : 1+(-k)*q≤0)
    (xLo : 0≤x) (yLo : 0<y) (yHi : y≤2*H/3) (right : x<q*y)
    (apex : (0,0)∈(ms 0).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  have sourceHigh : y<H := by linarith only [yHi,Hpos]
  have xToY : x<y := right.trans_le (by simpa using mul_le_mul_of_nonneg_right qHi yLo.le)
  have product := mul_le_mul_of_nonneg_left yHi (show 0≤k by linarith only [large])
  have coverage : x+(-k)*(H-y)≤((-k)/3+2/3)*H := by
    nlinarith only [product,yHi,xToY]
  exact escape_large_tilt_scaled_right_sources geo Hpos large qPos qHi wide
    (Or.inr coverage) xLo yLo sourceHigh right apex

/-- A source to the left of x=−qy can escape through the apex at
every height below the near mirror and any positive scale. -/
theorem escape_large_tilt_direct_left {ms : Fin 4 → Mirror} {k q H K x y : ℝ}
    (geo : Layout ms (-k) q H K) (Hpos : 0<H)
    (large : 35≤k) (qPos : 0<q) (qHi : q≤1) (yLo : 0<y) (yHi : y<H)
    (left : (-k)*y<x) (right : x<q*y) (west : x≤-q*y)
    (apex : (0,0)∈(ms 0).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  have leftMapped : (-k)*(y/H)<x/H := by
    rw [←mul_div_assoc]
    exact div_lt_div_of_pos_right left Hpos
  have westMapped : x/H≤-q*(y/H) := by
    rw [←mul_div_assoc]
    exact div_le_div_of_nonneg_right west Hpos.le
  exact escape_scaled_of_normalized geo Hpos right apex (fun mapped inside corner =>
    escape_large_tilt_direct_left_normalized mapped large qPos qHi (div_pos yLo Hpos)
      ((div_lt_one Hpos).mpr yHi) leftMapped inside corner westMapped)

/-- Escape for every source when the far separation satisfies the
relative bound, or when the source is in the lower two thirds. -/
theorem escape_large_tilt_triangle {ms : Fin 4 → Mirror} {k q H K x y : ℝ}
    (geo : Layout ms (-k) q H K) (Hpos : 0<H)
    (large : 35≤k) (qPos : 0<q) (qHi : q≤1) (wide : 1+(-k)*q≤0)
    (yLo : 0<y) (yHi : y<H) (coverage : K≤H+2*(H-y) ∨ y≤2*H/3)
    (left : (-k)*y<x) (right : x<q*y)
    (apex : (0,0)∈(ms 0).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  have low : 0<y/H := div_pos yLo Hpos
  have upper : y/H<1 := (div_lt_one Hpos).mpr yHi
  have covers : K/H≤1+2*(1-y/H) ∨ y/H≤2/3 := by
    rcases coverage with short | low
    · left
      have formula : 1+2*(1-y/H)=(H+2*(H-y))/H := by field_simp [Hpos.ne']
      rw [formula]
      exact div_le_div_of_nonneg_right short Hpos.le
    · exact Or.inr ((div_le_iff₀ Hpos).mpr (by linarith only [low]))
  have leftMapped : (-k)*(y/H)<x/H := by
    rw [←mul_div_assoc]
    exact div_lt_div_of_pos_right left Hpos
  exact escape_scaled_of_normalized geo Hpos right apex (fun mapped inside corner =>
    escape_large_tilt_triangle_normalized mapped large qPos qHi wide low upper covers
      leftMapped inside corner)

/-- Every launch point in the lower two thirds has an escape
independently of the far-mirror height. -/
theorem escape_large_tilt_lower_triangle {ms : Fin 4 → Mirror} {k q H K x y : ℝ}
    (geo : Layout ms (-k) q H K) (Hpos : 0<H)
    (large : 35≤k) (qPos : 0<q) (qHi : q≤1) (wide : 1+(-k)*q≤0)
    (yLo : 0<y) (yHi : y≤2*H/3) (left : (-k)*y<x) (right : x<q*y)
    (apex : (0,0)∈(ms 0).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ :=
  escape_large_tilt_triangle geo Hpos large qPos qHi wide yLo
    (by linarith only [yHi,Hpos]) (Or.inr yHi) left right apex

/-- Only the upper central strip requires the far-separation bound
in this result. The remaining launch points have an escape for any far level. -/
theorem escape_large_tilt_outside_upper_central_strip {ms : Fin 4 → Mirror} {k q H K x y : ℝ}
    (geo : Layout ms (-k) q H K) (Hpos : 0<H)
    (large : 35≤k) (qPos : 0<q) (qHi : q≤1) (wide : 1+(-k)*q≤0)
    (yLo : 0<y) (yHi : y<H) (covered : x≤-q*y ∨ y≤2*H/3)
    (left : (-k)*y<x) (right : x<q*y) (apex : (0,0)∈(ms 0).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  rcases covered with west | low
  · exact escape_large_tilt_direct_left geo Hpos large qPos qHi yLo yHi left right west apex
  · exact escape_large_tilt_lower_triangle geo Hpos large qPos qHi wide yLo low left right apex

private theorem pull_scaled_fan {ms : Fin 4 → Mirror} {H x y : ℝ}
    (hPos : 0<H) (fan : EscapeFan (fun i => (normalize H hPos).mirror (ms i)) (x/H,y/H)) :
    EscapeFan ms (x,y) := by
  let frame := normalize H hPos
  obtain ⟨a,b,δ,positive,noncollinear,escapes⟩ := fan
  refine ⟨scalePoint H a,scalePoint H b,δ,positive,?_,?_⟩
  · rw [area_scale_left,area_scale_right]
    exact mul_ne_zero hPos.ne' (mul_ne_zero hPos.ne' noncollinear)
  · intro u hu
    apply (MirrorTipFrame.map_tip_escape_iff frame ms _).mp
    have ray : frame.ray ⟨(x,y),advance (scalePoint H a) (scalePoint H b) u⟩=
        ⟨(x/H,y/H),advance a b u⟩ := by
      apply ray_eq
      · exact scaled_point H hPos (x,y)
      · apply Prod.ext <;>
          dsimp [frame,normalize,MirrorFrame.Frame.ray,MirrorFrame.Frame.vector,MirrorFrame.aligned,
            scalePoint,advance] <;> field_simp [hPos.ne'] <;> ring
    rw [ray]
    exact escapes u hu

/-- The open fan from a certified multi-pair path at any positive
near height, with the guaranteed spans expressed in original coordinates. -/
theorem open_fan_scaled_with_spans {ms : Fin 4 → Mirror} {k q H K x y : ℝ}
    (geo : Layout ms (-k) q H K) (hPos : 0<H) (large : 35≤k)
    (qPos : 0<q) (qHi : q≤1) (xLo : -y≤x) (xHi : x<y)
    (yLo : 0<y) (yHi : y<H) (right : x<q*y)
    (leftSpan : ∀ h∈Set.Icc (0:ℝ) H, (-k*h,h)∈(ms 0).closedSegment)
    (nearSpan : ∀ a∈Set.Icc (H*(nearRadiusFloor k (x/H)-k)) (-H/3:ℝ),
      (a,H)∈(ms 2).closedSegment)
    (disjoint : Disjoint (ms 0).closedSegment (ms 1).closedSegment) :
    EscapeFan ms (x,y) := by
  let frame := normalize H hPos
  let scene (i : Fin 4) := frame.mirror (ms i)
  have near : base (scene 2) 1 := by simpa [scene,frame,hPos.ne'] using scaled_base hPos geo.near
  have mapped : Layout scene (-k) q 1 (K/H) :=
    ⟨scaled_side hPos geo.left,scaled_side hPos geo.right,near,scaled_base hPos geo.far,
      (lt_div_iff₀ hPos).mpr (by simpa using geo.heights)⟩
  have leftCover (h : ℝ) (span : h∈Set.Icc (0:ℝ) 1) :
      (-k*h,h)∈(scene 0).closedSegment := by
    have bounds : h*H∈Set.Icc (0:ℝ) H := by
      constructor
      · exact mul_nonneg span.1 hPos.le
      · simpa only [one_mul] using mul_le_mul_of_nonneg_right span.2 hPos.le
    have part := (MirrorFrame.map_closedSegment frame ((-k)*(h*H),h*H) (ms 0)).mpr
      (leftSpan (h*H) bounds)
    change (normalize H hPos).point ((-k)*(h*H),h*H)∈(scene 0).closedSegment at part
    have point : (normalize H hPos).point ((-k)*(h*H),h*H)=(-k*h,h) := by
      rw [scaled_point]
      apply Prod.ext <;> dsimp only <;> field_simp [hPos.ne']
    simpa only [point] using part
  have nearCover (a : ℝ) (span : a∈Set.Icc (nearRadiusFloor k (x/H)-k) (-1/3:ℝ)) :
      (a,1)∈(scene 2).closedSegment := by
    have bounds : a*H∈Set.Icc (H*(nearRadiusFloor k (x/H)-k)) (-H/3:ℝ) := by
      refine ⟨?_,?_⟩
      · simpa only [mul_comm H (nearRadiusFloor k (x/H)-k)] using
          mul_le_mul_of_nonneg_right span.1 hPos.le
      · have h := mul_le_mul_of_nonneg_right span.2 hPos.le
        linarith only [h]
    have part := (MirrorFrame.map_closedSegment frame (a*H,H) (ms 2)).mpr (nearSpan (a*H) bounds)
    change (normalize H hPos).point (a*H,H)∈(scene 2).closedSegment at part
    simpa only [scaled_point,Prod.fst,Prod.snd,mul_div_cancel_right₀ _ hPos.ne',
      div_self hPos.ne'] using part
  have gap : Disjoint (scene 0).closedSegment (scene 1).closedSegment :=
    (MirrorFrame.map_disjoint frame (ms 0) (ms 1)).mpr disjoint
  have mappedRight : x/H<q*(y/H) := by
    rw [←mul_div_assoc]
    exact div_lt_div_of_pos_right right hPos
  apply pull_scaled_fan hPos
  exact open_fan_large_tilt_with_spans mapped large qPos qHi
    (by simpa only [neg_div] using div_le_div_of_nonneg_right xLo hPos.le)
    (div_lt_div_of_pos_right xHi hPos) (div_pos yLo hPos) ((div_lt_one hPos).mpr yHi)
    mappedRight leftCover nearCover gap

theorem source_outside_layout {ms : Fin 4 → Mirror} {p q H K x y : ℝ}
    (geo : Layout ms p q H K) (sourceLeft : p*y<x) (right : x<q*y) (yHi : y<H) :
    ∀ i, (x,y)∉(ms i).closedSegment := by
  intro i hit
  have values : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 := by omega
  obtain rfl | rfl | rfl | rfl :
      i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by
    rcases values with h | h | h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Or.inl (Fin.ext h))
    · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
    · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))
  · exact (sub_pos.mpr sourceLeft).ne' (ObtuseDirectTipAim.side_at_closed_point geo.left hit)
  · exact (sub_neg.mpr right).ne (ObtuseDirectTipAim.side_at_closed_point geo.right hit)
  · exact yHi.ne (ObtuseDirectTipAim.level_at_closed_point geo.near hit)
  · exact (yHi.trans geo.heights).ne (ObtuseDirectTipAim.level_at_closed_point geo.far hit)

/-- The certified scaled multipair construction has a nonempty open
escape interval that works with either tip convention. -/
theorem common_escape_interval_scaled_with_spans {ms : Fin 4 → Mirror} {k q H K x y : ℝ}
    (geo : Layout ms (-k) q H K) (hPos : 0<H) (large : 35≤k)
    (qPos : 0<q) (qHi : q≤1) (xLo : -y≤x) (xHi : x<y)
    (yLo : 0<y) (yHi : y<H) (right : x<q*y)
    (leftSpan : ∀ h∈Set.Icc (0:ℝ) H, (-k*h,h)∈(ms 0).closedSegment)
    (nearSpan : ∀ a∈Set.Icc (H*(nearRadiusFloor k (x/H)-k)) (-H/3:ℝ),
      (a,H)∈(ms 2).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ h s : ℝ, h≠0 ∧ MirrorEndpointPerturbation.HoldsNear s (fun v =>
      EscapesWithReflectingTips ms ⟨(x,y),(h,h*v)⟩ ∧ Escapes ms ⟨(x,y),(h,h*v)⟩) := by
  have sourceLeft : (-k)*y<x := by
    nlinarith only [xLo,mul_pos (show 0<k-1 by linarith only [large]) yLo]
  exact common_escape_interval_of_fan (source_outside_layout geo sourceLeft right yHi) disjoint
    (open_fan_scaled_with_spans geo hPos large qPos qHi xLo xHi yLo yHi right
      leftSpan nearSpan (disjoint 0 1 (by decide)))

theorem open_fan_scaled_of_normalized_scene {ms : Fin 4 → Mirror} {p q H K x y : ℝ}
    (geo : Layout ms p q H K) (hPos : 0<H) (left : p*y<x) (right : x<q*y)
    (apex : (0,0)∈(ms 0).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (normalizedFan : let scene (i : Fin 4) := (normalizationFrame H hPos).mirror (ms i)
      Layout scene p q 1 (K/H) →
      p*(y/H)<x/H → x/H<q*(y/H) → (0,0)∈(scene 0).closedSegment →
      (∀ i j, i≠j → Disjoint (scene i).closedSegment (scene j).closedSegment) →
      EscapeFan scene (x/H,y/H)) :
    EscapeFan ms (x,y) := by
  let frame := normalize H hPos
  let scene (i : Fin 4) := frame.mirror (ms i)
  have near : base (scene 2) 1 := by simpa [scene,frame,hPos.ne'] using scaled_base hPos geo.near
  have mapped : Layout scene p q 1 (K/H) :=
    ⟨scaled_side hPos geo.left,scaled_side hPos geo.right,near,scaled_base hPos geo.far,
      (lt_div_iff₀ hPos).mpr (by simpa using geo.heights)⟩
  have corner : (0,0)∈(scene 0).closedSegment := by
    have transports := (MirrorFrame.map_closedSegment frame ((0,0):Point) (ms 0)).mpr apex
    simpa [scene,frame,scaled_point] using transports
  have mappedDisjoint (i j : Fin 4) (distinct : i≠j) :
      Disjoint (scene i).closedSegment (scene j).closedSegment :=
    (MirrorFrame.map_disjoint frame (ms i) (ms j)).mpr (disjoint i j distinct)
  have leftMapped : p*(y/H)<x/H := by
    rw [←mul_div_assoc]
    exact div_lt_div_of_pos_right left hPos
  have rightMapped : x/H<q*(y/H) := by
    rw [←mul_div_assoc]
    exact div_lt_div_of_pos_right right hPos
  exact pull_scaled_fan hPos (normalizedFan mapped leftMapped rightMapped corner mappedDisjoint)

theorem open_fan_scaled_of_normalized {ms : Fin 4 → Mirror} {p q H K x y : ℝ}
    (geo : Layout ms p q H K) (hPos : 0<H) (left : p*y<x) (right : x<q*y)
    (apex : (0,0)∈(ms 0).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (normalizedFan : ∀ {scene : Fin 4 → Mirror}, Layout scene p q 1 (K/H) →
      p*(y/H)<x/H → x/H<q*(y/H) → (0,0)∈(scene 0).closedSegment →
      (∀ i j, i≠j → Disjoint (scene i).closedSegment (scene j).closedSegment) →
      EscapeFan scene (x/H,y/H)) :
    EscapeFan ms (x,y) :=
  open_fan_scaled_of_normalized_scene geo hPos left right apex disjoint normalizedFan

/-- Escape directions form an open fan throughout the covered region,
even for arbitrary segment lengths. -/
theorem open_fan_large_tilt_triangle {ms : Fin 4 → Mirror} {k q H K x y : ℝ}
    (geo : Layout ms (-k) q H K) (hPos : 0<H)
    (large : 35≤k) (qPos : 0<q) (qHi : q≤1) (wide : 1+(-k)*q≤0)
    (yLo : 0<y) (yHi : y<H) (coverage : K≤H+2*(H-y) ∨ y≤2*H/3)
    (left : (-k)*y<x) (right : x<q*y)
    (apex : (0,0)∈(ms 0).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    EscapeFan ms (x,y) := by
  have covers : K/H≤1+2*(1-y/H) ∨ y/H≤2/3 := by
    rcases coverage with short | low
    · left
      have formula : 1+2*(1-y/H)=(H+2*(H-y))/H := by field_simp [hPos.ne']
      rw [formula]
      exact div_le_div_of_nonneg_right short hPos.le
    · exact Or.inr ((div_le_iff₀ hPos).mpr (by linarith only [low]))
  exact open_fan_scaled_of_normalized geo hPos left right apex disjoint
    (fun mapped l r corner gap => ReflectingCornerEscapeFan.open_fan_large_tilt_triangle_normalized
      mapped large qPos qHi wide (div_pos yLo hPos) ((div_lt_one hPos).mpr yHi)
      covers l r corner gap)

/-- The far-corner projections control the angular escape in original coordinates. -/
theorem open_fan_large_tilt_of_corner_bounds {ms : Fin 4 → Mirror} {k q H K x y : ℝ}
    (geo : Layout ms (-k) q H K) (hPos : 0<H)
    (large : 35≤k) (qPos : 0<q) (qHi : q≤1) (wide : 1+(-k)*q≤0)
    (yLo : 0<y) (yHi : y<H) (left : (-k)*y<x) (right : x<q*y)
    (apex : (0,0)∈(ms 0).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (leftBound : (K-H)/(K-y)*(x+k*y)≤H*nearRadiusFloor k (x/H))
    (rightBound : -H/3≤q*H+(K-H)/(K-y)*(x-q*y)) :
    EscapeFan ms (x,y) := by
  have ratio : (K/H-1)/(K/H-y/H)=(K-H)/(K-y) := by
    rw [show K/H-1=(K-H)/H by field_simp [hPos.ne'], ←sub_div]
    exact div_div_div_cancel_right₀ hPos.ne' _ _
  have left' : (K/H-1)/(K/H-y/H)*(x/H+k*(y/H))≤nearRadiusFloor k (x/H) := by
    rw [ratio, ←mul_div_assoc, ←add_div, ←mul_div_assoc, div_le_iff₀ hPos]
    simpa only [mul_comm H (nearRadiusFloor k (x/H))] using leftBound
  have right' : (-1/3:ℝ)≤q+(K/H-1)/(K/H-y/H)*(x/H-q*(y/H)) := by
    rw [ratio, ←mul_div_assoc, ←sub_div, ←mul_div_assoc]
    have eq : q+((K-H)/(K-y)*(x-q*y))/H =
        (q*H+(K-H)/(K-y)*(x-q*y))/H := by field_simp [hPos.ne']
    rw [eq, le_div_iff₀ hPos]
    linarith only [rightBound]
  exact open_fan_scaled_of_normalized geo hPos left right apex disjoint
    (fun mapped l r corner gap =>
      ReflectingCornerEscapeFan.open_fan_large_tilt_of_corner_bounds_normalized mapped large
        qPos qHi wide (div_pos yLo hPos) ((div_lt_one hPos).mpr yHi) l r corner gap left' right')

/-- Every direction in this open interval escapes with either tip convention. -/
theorem common_escape_interval_large_tilt_triangle {ms : Fin 4 → Mirror} {k q H K x y : ℝ}
    (geo : Layout ms (-k) q H K) (hPos : 0<H)
    (large : 35≤k) (qPos : 0<q) (qHi : q≤1) (wide : 1+(-k)*q≤0)
    (yLo : 0<y) (yHi : y<H) (coverage : K≤H+2*(H-y) ∨ y≤2*H/3)
    (left : (-k)*y<x) (right : x<q*y)
    (apex : (0,0)∈(ms 0).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ h s : ℝ, h≠0 ∧ MirrorEndpointPerturbation.HoldsNear s (fun v =>
      EscapesWithReflectingTips ms ⟨(x,y),(h,h*v)⟩ ∧ Escapes ms ⟨(x,y),(h,h*v)⟩) :=
  common_escape_interval_of_fan (source_outside_layout geo left right yHi) disjoint
    (open_fan_large_tilt_triangle geo hPos large qPos qHi wide yLo yHi coverage left right apex disjoint)

/-- The interval guaranteed by the actual corner projections works for
both reflecting and transparent tips. -/
theorem common_escape_interval_large_tilt_of_corner_bounds {ms : Fin 4 → Mirror} {k q H K x y : ℝ}
    (geo : Layout ms (-k) q H K) (hPos : 0<H)
    (large : 35≤k) (qPos : 0<q) (qHi : q≤1) (wide : 1+(-k)*q≤0)
    (yLo : 0<y) (yHi : y<H) (left : (-k)*y<x) (right : x<q*y)
    (apex : (0,0)∈(ms 0).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (leftBound : (K-H)/(K-y)*(x+k*y)≤H*nearRadiusFloor k (x/H))
    (rightBound : -H/3≤q*H+(K-H)/(K-y)*(x-q*y)) :
    ∃ h s : ℝ, h≠0 ∧ MirrorEndpointPerturbation.HoldsNear s (fun v =>
      EscapesWithReflectingTips ms ⟨(x,y),(h,h*v)⟩ ∧ Escapes ms ⟨(x,y),(h,h*v)⟩) :=
  common_escape_interval_of_fan (source_outside_layout geo left right yHi) disjoint
    (open_fan_large_tilt_of_corner_bounds geo hPos large qPos qHi wide yLo yHi left right
      apex disjoint leftBound rightBound)

/-- If the limiting corner projections meet the bounds, the far mirror
can lie at any height above the near one. -/
theorem common_escape_interval_large_tilt_any_far_height {ms : Fin 4 → Mirror} {k q H K x y : ℝ}
    (geo : Layout ms (-k) q H K) (hPos : 0<H)
    (large : 35≤k) (qPos : 0<q) (qHi : q≤1) (wide : 1+(-k)*q≤0)
    (yLo : 0<y) (yHi : y<H) (left : (-k)*y<x) (right : x<q*y)
    (apex : (0,0)∈(ms 0).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (leftLimit : x+k*y≤H*nearRadiusFloor k (x/H))
    (rightLimit : -H/3≤x+q*(H-y)) :
    ∃ h s : ℝ, h≠0 ∧ MirrorEndpointPerturbation.HoldsNear s (fun v =>
      EscapesWithReflectingTips ms ⟨(x,y),(h,h*v)⟩ ∧ Escapes ms ⟨(x,y),(h,h*v)⟩) := by
  have ratio_le : (K-H)/(K-y)≤1 :=
    (div_le_one (sub_pos.mpr (yHi.trans geo.heights))).mpr (by linarith only [yHi])
  apply common_escape_interval_large_tilt_of_corner_bounds geo hPos large qPos qHi wide yLo yHi
    left right apex disjoint
  · have growth : 0≤x+k*y := by linarith only [left]
    have bound : (K-H)/(K-y)*(x+k*y)≤x+k*y := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right ratio_le growth
    exact bound.trans leftLimit
  · have bound := mul_le_mul_of_nonpos_right ratio_le (sub_nonpos.mpr right.le)
    nlinarith only [bound,rightLimit]

#print axioms escape_in_scaled_bands
#print axioms escape_large_tilt_scaled
#print axioms escape_large_tilt_scaled_right_sources
#print axioms escape_large_tilt_lower_right
#print axioms escape_large_tilt_direct_left
#print axioms escape_large_tilt_triangle
#print axioms escape_large_tilt_lower_triangle
#print axioms escape_large_tilt_outside_upper_central_strip
#print axioms open_fan_scaled_with_spans
#print axioms common_escape_interval_scaled_with_spans
#print axioms open_fan_large_tilt_triangle
#print axioms common_escape_interval_large_tilt_triangle
#print axioms common_escape_interval_large_tilt_of_corner_bounds
#print axioms common_escape_interval_large_tilt_any_far_height

end OMA.S_mo_286155.AdaptiveApex
