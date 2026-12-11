import ObtuseCapAngularBudget
import ObtuseUnfoldedLandingWindows

namespace OMA.S_mo_286155.ObtuseCapTerminalProjection

open MirrorSlopeCells (Affine)
open MirrorWordUnfold TrapezoidBase ObtuseReturnBranchDomain ObtuseFiniteAngularSurvival
open ObtuseCapAngularBudget ObtuseUnfoldedLandingWindows

noncomputable def drop (H : ℝ) (a b : Point) : Affine :=
  ⟨H-a.2,a.2-b.2⟩

noncomputable def offset (x : ℝ) (a b : Point) : Affine :=
  ⟨a.1-x,b.1-a.1⟩

/-- Retain points on an unfolded terminal segment that are at least
`δ` below the launch height and compatible with some launch position
and some slope in the indicated closed bands. -/
noncomputable def terminalParameters (H δ : ℝ) (start slopes : Point) (a b : Point) : Point :=
  let T := drop H a b
  let west := offset start.1 a b
  let east := offset start.2 a b
  clip (clip (clip (0,1) (T.sub ⟨δ,0⟩)) (west.sub (T.scale slopes.1)))
    ((T.scale slopes.2).sub east)

theorem terminal_parameters_iff {H δ : ℝ} {start slopes a b : Point} {t : ℝ} :
    let P := terminalParameters H δ start slopes a b
    let T := (drop H a b).eval t
    (P.1≤t ∧ t≤P.2) ↔ (0≤t ∧ t≤1) ∧ δ≤T ∧
      slopes.1*T≤(offset start.1 a b).eval t ∧ (offset start.2 a b).eval t≤slopes.2*T := by
  have evalSub (f g : Affine) : (f.sub g).eval t=f.eval t-g.eval t := by
    dsimp [Affine.sub,Affine.eval]
    ring
  have evalScale (f : Affine) (z : ℝ) : (f.scale z).eval t=z*f.eval t := by
    dsimp [Affine.scale,Affine.eval]
    ring
  have constant : (⟨δ,0⟩ : Affine).eval t=δ := by simp [Affine.eval]
  simp only [terminalParameters,clip_iff,evalSub,evalScale,constant,sub_nonneg]
  constructor
  · rintro ⟨⟨⟨range,margin⟩,west⟩,east⟩
    exact ⟨range,margin,west,east⟩
  · rintro ⟨range,margin,west,east⟩
    exact ⟨⟨⟨range,margin⟩,west⟩,east⟩

/-- Bounds computed from the two clipped terminal endpoints and the
two start endpoints. An empty projection contributes a singleton. -/
noncomputable def terminalSlopeInterval (H δ : ℝ) (start slopes : Point) (a b : Point) : Point :=
  let P := terminalParameters H δ start slopes a b
  let T := drop H a b
  let west := offset start.1 a b
  let east := offset start.2 a b
  let lo := max slopes.1 (min (east.eval P.1/T.eval P.1) (east.eval P.2/T.eval P.2))
  let hi := min slopes.2 (max (west.eval P.1/T.eval P.1) (west.eval P.2/T.eval P.2))
  if P.1≤P.2 ∧ lo≤hi then (lo,hi) else (slopes.1,slopes.1)

theorem ordered_terminal_interval (H δ : ℝ) (start slopes : Point) (a b : Point) :
    let I := terminalSlopeInterval H δ start slopes a b
    I.1≤I.2 := by
  dsimp only [terminalSlopeInterval]
  split
  · rename_i valid
    exact valid.2
  · exact le_rfl

private theorem ratio_between_endpoint_ratios (T X : Affine) {l t h : ℝ}
    (lo : l≤t) (hi : t≤h) (a : 0<T.eval l) (b : 0<T.eval h) (positive : 0<T.eval t) :
    min (X.eval l/T.eval l) (X.eval h/T.eval h)≤X.eval t/T.eval t ∧
      X.eval t/T.eval t≤max (X.eval l/T.eval l) (X.eval h/T.eval h) := by
  let lower := min (X.eval l/T.eval l) (X.eval h/T.eval h)
  let upper := max (X.eval l/T.eval l) (X.eval h/T.eval h)
  let f := X.sub (T.scale lower)
  let g := (T.scale upper).sub X
  have fEval (s : ℝ) : f.eval s=X.eval s-lower*T.eval s := by
    dsimp [f,Affine.eval,Affine.sub,Affine.scale]
    ring
  have gEval (s : ℝ) : g.eval s=upper*T.eval s-X.eval s := by
    dsimp [g,Affine.eval,Affine.sub,Affine.scale]
    ring
  have low := affine_lower_bound_between f lo hi
    (d:=0) (by rw [fEval,sub_nonneg]; exact (le_div_iff₀ a).mp (min_le_left _ _))
    (by rw [fEval,sub_nonneg]; exact (le_div_iff₀ b).mp (min_le_right _ _))
  have high := affine_lower_bound_between g lo hi
    (d:=0) (by rw [gEval,sub_nonneg]; exact (div_le_iff₀ a).mp (le_max_left _ _))
    (by rw [gEval,sub_nonneg]; exact (div_le_iff₀ b).mp (le_max_right _ _))
  rw [fEval,sub_nonneg] at low
  rw [gEval,sub_nonneg] at high
  exact ⟨(le_div_iff₀ positive).mpr low,(div_le_iff₀ positive).mpr high⟩

/-- Test all launch positions on the horizontal segment at once. -/
theorem terminal_interval_covers {H δ x u t : ℝ} {start slopes a b : Point}
    (positive : 0<δ) (position : x∈Set.Icc start.1 start.2) (angle : u∈Set.Icc slopes.1 slopes.2)
    (parameter : t∈Set.Icc (0:ℝ) 1) (margin : δ≤(drop H a b).eval t)
    (aim : (offset x a b).eval t=u*(drop H a b).eval t) :
    let I := terminalSlopeInterval H δ start slopes a b
    u∈Set.Icc I.1 I.2 := by
  let P := terminalParameters H δ start slopes a b
  let T := drop H a b
  let west := offset start.1 a b
  let east := offset start.2 a b
  have Tpos := positive.trans_le margin
  have toWest : u*T.eval t≤west.eval t := by
    dsimp [west,offset,Affine.eval] at aim ⊢
    linarith only [aim,position.1]
  have toEast : east.eval t≤u*T.eval t := by
    dsimp [east,offset,Affine.eval] at aim ⊢
    linarith only [aim,position.2]
  have compatible : P.1≤t ∧ t≤P.2 := terminal_parameters_iff.mpr
    ⟨parameter,margin,(mul_le_mul_of_nonneg_right angle.1 Tpos.le).trans toWest,
      toEast.trans (mul_le_mul_of_nonneg_right angle.2 Tpos.le)⟩
  have ordered := compatible.1.trans compatible.2
  have lowT : 0<T.eval P.1 := positive.trans_le (terminal_parameters_iff.mp ⟨le_rfl,ordered⟩).2.1
  have highT : 0<T.eval P.2 := positive.trans_le (terminal_parameters_iff.mp ⟨ordered,le_rfl⟩).2.1
  have lower := (ratio_between_endpoint_ratios T east compatible.1 compatible.2 lowT highT Tpos).1.trans
    ((div_le_iff₀ Tpos).mpr toEast)
  have upper := ((le_div_iff₀ Tpos).mpr toWest).trans
    (ratio_between_endpoint_ratios T west compatible.1 compatible.2 lowT highT Tpos).2
  have loU := max_le angle.1 lower
  have uHi := le_min angle.2 upper
  have valid := And.intro ordered (loU.trans uHi)
  have projected : terminalSlopeInterval H δ start slopes a b =
      (max slopes.1 (min (east.eval P.1/T.eval P.1) (east.eval P.2/T.eval P.2)),
        min slopes.2 (max (west.eval P.1/T.eval P.1) (west.eval P.2/T.eval P.2))) := by
    unfold terminalSlopeInterval
    exact if_pos valid
  rw [projected]
  exact ⟨loU,uHi⟩


/-- On the open slope band the projection is exact for straight
unfolded flights between the start and clipped terminal segments. -/
theorem terminal_interval_iff_exists {H δ u : ℝ} {start slopes a b : Point}
    (positive : 0<δ) (startOrdered : start.1≤start.2) (angle : u∈Set.Ioo slopes.1 slopes.2) :
    let I := terminalSlopeInterval H δ start slopes a b
    u∈Set.Icc I.1 I.2 ↔
      ∃ x∈Set.Icc start.1 start.2, ∃ t∈Set.Icc (0:ℝ) 1,
        δ≤(drop H a b).eval t ∧ (offset x a b).eval t=u*(drop H a b).eval t := by
  intro I
  constructor
  · intro inI
    let P := terminalParameters H δ start slopes a b
    let T := drop H a b
    let west := offset start.1 a b
    let east := offset start.2 a b
    let lo := max slopes.1 (min (east.eval P.1/T.eval P.1) (east.eval P.2/T.eval P.2))
    let hi := min slopes.2 (max (west.eval P.1/T.eval P.1) (west.eval P.2/T.eval P.2))
    have shape : I=(if P.1≤P.2 ∧ lo≤hi then (lo,hi) else (slopes.1,slopes.1)) := rfl
    have valid : P.1≤P.2 ∧ lo≤hi := by
      by_contra missing
      rw [shape,if_neg missing] at inI
      exact angle.1.not_ge inI.2
    rw [shape,if_pos valid] at inI
    have atLeft : P.1∈Set.Icc P.1 P.2 := ⟨le_rfl,valid.1⟩
    have atRight : P.2∈Set.Icc P.1 P.2 := ⟨valid.1,le_rfl⟩
    have forward (t : ℝ) (member : t∈Set.Icc P.1 P.2) : 0<T.eval t :=
      positive.trans_le (terminal_parameters_iff.mp member).2.1
    let X (t : ℝ) := (offset 0 a b).eval t-u*T.eval t
    have below : ∃ t∈Set.Icc P.1 P.2, X t≤start.2 := by
      have occurs := min_le_iff.mp ((le_max_right _ _).trans inI.1)
      rcases occurs with left | right
      · refine ⟨P.1,atLeft,?_⟩
        have h := (div_le_iff₀ (forward _ atLeft)).mp left
        dsimp [X,east,offset,Affine.eval] at h ⊢
        linarith only [h]
      · refine ⟨P.2,atRight,?_⟩
        have h := (div_le_iff₀ (forward _ atRight)).mp right
        dsimp [X,east,offset,Affine.eval] at h ⊢
        linarith only [h]
    have above : ∃ t∈Set.Icc P.1 P.2, start.1≤X t := by
      have occurs := le_max_iff.mp (inI.2.trans (min_le_right _ _))
      rcases occurs with left | right
      · refine ⟨P.1,atLeft,?_⟩
        have h := (le_div_iff₀ (forward _ atLeft)).mp left
        dsimp [X,west,offset,Affine.eval] at h ⊢
        linarith only [h]
      · refine ⟨P.2,atRight,?_⟩
        have h := (le_div_iff₀ (forward _ atRight)).mp right
        dsimp [X,west,offset,Affine.eval] at h ⊢
        linarith only [h]
    obtain ⟨s,inS,below⟩ := below
    obtain ⟨r,inR,above⟩ := above
    have possible : ∃ t∈Set.Icc P.1 P.2, X t∈Set.Icc start.1 start.2 := by
      by_cases usable : start.1≤X s
      · exact ⟨s,inS,usable,below⟩
      · have continuous : Continuous X := by dsimp [X,offset,drop,T,Affine.eval]; fun_prop
        have between : start.1∈Set.uIcc (X s) (X r) := Set.mem_uIcc.mpr
          (Or.inl ⟨le_of_not_ge usable,above⟩)
        obtain ⟨t,member,value⟩ := intermediate_value_uIcc continuous.continuousOn between
        have stays : t∈Set.Icc P.1 P.2 := by
          rcases Set.mem_uIcc.mp member with ordered | reversed
          · exact ⟨inS.1.trans ordered.1,ordered.2.trans inR.2⟩
          · exact ⟨inR.1.trans reversed.1,reversed.2.trans inS.2⟩
        refine ⟨t,stays,?_⟩
        rw [value]
        exact ⟨le_rfl,startOrdered⟩
    obtain ⟨t,member,position⟩ := possible
    have bounds := terminal_parameters_iff.mp member
    refine ⟨X t,position,t,bounds.1,bounds.2.1,?_⟩
    dsimp [X,T,offset,Affine.eval]
    ring
  · rintro ⟨x,position,t,parameter,margin,aim⟩
    exact terminal_interval_covers positive position ⟨angle.1.le,angle.2.le⟩ parameter margin aim

private theorem word_point_at_parameter (w : List Mirror) (m : Mirror) {z : Point}
    (onMirror : z∈m.closedSegment) :
    ∃ t∈Set.Icc (0:ℝ) 1,
      let a := wordPoint w m.startPoint
      let b := wordPoint w m.endPoint
      wordPoint w z=advance a (b.1-a.1,b.2-a.2) t := by
  obtain ⟨t,lo,hi,location⟩ := onMirror
  refine ⟨t,⟨lo,hi⟩,?_⟩
  rw [location,word_advance]
  have mapped : (wordLinear w).apply m.tangent =
      ((wordPoint w m.endPoint).1-(wordPoint w m.startPoint).1,
        (wordPoint w m.endPoint).2-(wordPoint w m.startPoint).2) := by
    rw [word_affine w m.startPoint,word_affine w m.endPoint]
    apply Prod.ext <;> dsimp [Mirror.tangent,Orthogonal.apply,advance] <;> ring
  rw [mapped]

/-- A uniform lower bound on the unfolded vertical drop per hit for
downward speed normalized to one and slopes bounded by `M`. -/
noncomputable def dropPerHit (δ M : ℝ) : ℝ := δ/(2*(2+M*M))

/-- A physical prefix supplies a point on its unfolded terminal
segment, with a lower bound on the total vertical flight. -/
theorem physical_prefix_terminal_coordinates {n : ℕ} {ms : Fin n → Mirror} {δ M : ℝ}
    (nonneg : 0≤δ)
    (gap : ∀ i j, i≠j → ∀ p∈(ms i).closedSegment, ∀ q∈(ms j).closedSegment,
      δ≤MirrorSeparation.distance p q)
    (Mnonneg : 0≤M) {cap i : Fin n} {H u J : ℝ} {w : List (Fin n)} {b : Ray}
    (uBound : |u|≤M)
    (initial : (downwardRay H u J).origin∈(ms cap).closedSegment)
    (path : Follows ms w (downwardRay H u J) b) (last : b.origin∈(ms i).closedSegment) :
    let a := wordPoint (w.map ms) (ms i).startPoint
    let z := wordPoint (w.map ms) (ms i).endPoint
    ∃ t∈Set.Icc (0:ℝ) 1, (w.length:ℝ)*dropPerHit δ M≤(drop H a z).eval t ∧
      (offset (J-H*u) a z).eval t=u*(drop H a z).eval t := by
  intro a z
  let r := downwardRay H u J
  have sq := (sq_le_sq₀ (abs_nonneg u) Mnonneg).mpr uBound
  rw [sq_abs] at sq
  have energy : dot r.direction r.direction=u*u+1 := by simp [r,downwardRay,dot]
  have denom : 0<2*(1+(u*u+1)) := by nlinarith only [sq_nonneg u]
  obtain ⟨T,cost,flight⟩ := unfold_interior_with_separation denom gap path energy ⟨cap,initial⟩
  have step : dropPerHit δ M≤δ/(2*(1+(u*u+1))) := div_le_div_of_nonneg_left nonneg denom (by
    change 2*(1+(u*u+1))≤2*(2+M*M)
    nlinarith only [sq])
  have elapsed : (w.length:ℝ)*dropPerHit δ M≤T :=
    (mul_le_mul_of_nonneg_left step (by positivity)).trans cost
  obtain ⟨s,parameter,land⟩ := word_point_at_parameter (w.map ms) (ms i) last
  change wordPoint (w.map ms) b.origin=advance a (z.1-a.1,z.2-a.2) s at land
  have level := congrArg Prod.snd (land.symm.trans flight)
  have across := congrArg Prod.fst (land.symm.trans flight)
  dsimp [advance,downwardRay] at level across
  have vertical : (drop H a z).eval s=T := by
    dsimp [drop,Affine.eval]
    linarith only [level]
  have aim : (offset (J-H*u) a z).eval s=u*(drop H a z).eval s := by
    rw [vertical]
    dsimp [offset,Affine.eval]
    linarith only [across]
  exact ⟨s,parameter,vertical.symm ▸ elapsed,aim⟩

/-- Project a physical depth-`d` path into the direction window
computed solely from its unfolded final mirror and the start mirror. -/
theorem physical_prefix_in_terminal_interval {n : ℕ} {ms : Fin n → Mirror} {δ M : ℝ}
    (positive : 0<δ)
    (gap : ∀ i j, i≠j → ∀ p∈(ms i).closedSegment, ∀ q∈(ms j).closedSegment,
      δ≤MirrorSeparation.distance p q)
    (Mnonneg : 0≤M)
    {cap i : Fin n} {H u J lo hi : ℝ} {w : List (Fin n)} {b : Ray}
    (flat : base (ms cap) H) (nonempty : w≠[]) (angle : u∈Set.Icc lo hi) (uBound : |u|≤M)
    (initial : (downwardRay H u J).origin∈(ms cap).closedSegment)
    (path : Follows ms w (downwardRay H u J) b) (last : b.origin∈(ms i).closedSegment) :
    let S := (min (ms cap).startPoint.1 (ms cap).endPoint.1,
      max (ms cap).startPoint.1 (ms cap).endPoint.1)
    let a := wordPoint (w.map ms) (ms i).startPoint
    let z := wordPoint (w.map ms) (ms i).endPoint
    let I := terminalSlopeInterval H ((w.length:ℝ)*dropPerHit δ M) S (lo,hi) a z
    u∈Set.Icc I.1 I.2 := by
  intro S a z I
  have cPos : 0<dropPerHit δ M := div_pos positive (by positivity)
  obtain ⟨s,parameter,elapsed,aim⟩ :=
    physical_prefix_terminal_coordinates positive.le gap Mnonneg uBound initial path last
  have start : J-H*u∈Set.Icc S.1 S.2 :=
    (ObtuseCornerReduction.horizontal_closed flat (J-H*u)).mp initial
  have depth : 0<w.length := List.length_pos_iff.mpr nonempty
  refine terminal_interval_covers (mul_pos (Nat.cast_pos.mpr depth) cPos) start angle parameter elapsed aim

/-- A checked list of terminal endpoints covers the closure of the
physical depth projection within the open slope band. -/
theorem cap_terminal_projection_cover {n : ℕ} {ms : Fin n → Mirror} {δ M : ℝ}
    (positive : 0<δ)
    (gap : ∀ i j, i≠j → ∀ p∈(ms i).closedSegment, ∀ q∈(ms j).closedSegment,
      δ≤MirrorSeparation.distance p q)
    (Mnonneg : 0≤M) {cap : Fin n} {H lo hi : ℝ} {depth : ℕ} (depthPos : 0<depth)
    (flat : base (ms cap) H) (bounded : ∀ u∈Set.Ioo lo hi, |u|≤M)
    (copies : List (Point × Point))
    (complete : ∀ u∈Set.Ioo lo hi, ∀ J w b i, w.length=depth →
        (downwardRay H u J).origin∈(ms cap).closedSegment →
        Follows ms w (downwardRay H u J) b → b.origin∈(ms i).closedSegment →
        (wordPoint (w.map ms) (ms i).startPoint,wordPoint (w.map ms) (ms i).endPoint)∈copies) :
    let S := (min (ms cap).startPoint.1 (ms cap).endPoint.1,
      max (ms cap).startPoint.1 (ms cap).endPoint.1)
    let bands := copies.map (fun (a,z) => terminalSlopeInterval H ((depth:ℝ)*dropPerHit δ M) S (lo,hi) a z)
    ∀ u∈Set.Ioo lo hi, u∈closure (downwardPrefixSlopes ms (ms cap) H depth) →
      ∃ I∈bands, u∈Set.Icc I.1 I.2 := by
  classical
  intro S bands
  let covered := ⋃ I∈bands.toFinset, Set.Icc I.1 I.2
  have closed : IsClosed covered := isClosed_biUnion_finset fun _ _ => isClosed_Icc
  have incl : Set.Ioo lo hi ∩ downwardPrefixSlopes ms (ms cap) H depth ⊆ covered := by
    rintro u ⟨member,J,initial,w,b,length,path⟩
    have nonempty : w≠[] := by intro empty; simp [empty] at length; omega
    obtain ⟨i,last⟩ := final_in_mirror path nonempty
    have fits := physical_prefix_in_terminal_interval positive gap Mnonneg flat nonempty
      ⟨member.1.le,member.2.le⟩ (bounded u member) initial path last
    rw [length] at fits
    have listed := complete u member J w b i length initial path last
    exact Set.mem_biUnion (List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,listed,rfl⟩)) fits
  intro u member survives
  have within := closure_minimal incl closed (isOpen_Ioo.inter_closure ⟨member,survives⟩)
  obtain ⟨I,listed,inInterval⟩ := Set.mem_iUnion₂.mp within
  exact ⟨I,List.mem_toFinset.mp listed,inInterval⟩

/-- Any sufficiently short closed cover of the finite survival
projection proves an open angular gap. -/
theorem gap_of_short_terminal_projection {n : ℕ} {ms : Fin n → Mirror}
    {cap : Fin n} {H lo hi : ℝ} {depth : ℕ}
    (wide : lo<hi) (bands : List Point) (ordered : ∀ I∈bands, I.1≤I.2)
    (cover : ∀ u∈Set.Ioo lo hi, u∈closure (downwardPrefixSlopes ms (ms cap) H depth) →
      ∃ I∈bands, u∈Set.Icc I.1 I.2)
    (short : (bands.map (fun I => I.2-I.1)).sum<hi-lo) :
    ∃ u∈Set.Ioo lo hi, u∉closure (downwardPrefixSlopes ms (ms cap) H depth) := by
  by_contra! full
  have required := ObtuseCapLandingSpread.interval_cover_length bands wide ordered
    (fun u left right => cover u ⟨left,right⟩ (full u ⟨left,right⟩))
  exact short.not_ge required

/-- The target crosses the launch level. Clipping at vertical drop
one leaves exactly the displayed range in the open slope chart. -/
theorem terminal_projection_crossing_example :
    terminalSlopeInterval 1 1 (0,1) (-3,4) (4,-3) (2,3)=(3/4,3) := by
  norm_num [terminalSlopeInterval,terminalParameters,clip,drop,offset,Affine.sub,Affine.scale,Affine.eval]

#print axioms terminal_parameters_iff
#print axioms terminal_interval_covers
#print axioms terminal_interval_iff_exists
#print axioms physical_prefix_terminal_coordinates
#print axioms physical_prefix_in_terminal_interval
#print axioms cap_terminal_projection_cover
#print axioms gap_of_short_terminal_projection
#print axioms terminal_projection_crossing_example

end OMA.S_mo_286155.ObtuseCapTerminalProjection
