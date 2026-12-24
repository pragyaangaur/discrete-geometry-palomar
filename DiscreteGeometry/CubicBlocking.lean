module

public import Mathlib.Algebra.Field.MinimalAxioms
public import Mathlib.Algebra.CharP.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic

@[expose] public section

namespace DiscreteGeometry.CubicBlocking

/-- F₃[α] with α³=α+1, represented by three coefficients. -/
structure GF27 where
  a : ZMod 3
  b : ZMod 3
  c : ZMod 3
  deriving DecidableEq, Repr

@[ext] theorem GF27.ext' {x y : GF27} (ha : x.a=y.a) (hb : x.b=y.b) (hc : x.c=y.c) : x=y := by
  cases x; cases y; simp_all

instance : Fintype GF27 := Fintype.ofEquiv (ZMod 3 × ZMod 3 × ZMod 3)
  ⟨fun p => ⟨p.1,p.2.1,p.2.2⟩,fun p => (p.a,p.b,p.c),by intro x; rfl,by intro x; cases x; rfl⟩

def elt (n : ℕ) : GF27 := ⟨(n%3 : ℕ),(n/3%3 : ℕ),(n/9 : ℕ)⟩
def code (x : GF27) : ℕ := x.a.val+3*x.b.val+9*x.c.val

def plus (x y : GF27) : GF27 := ⟨x.a+y.a,x.b+y.b,x.c+y.c⟩
def neg (x : GF27) : GF27 := ⟨-x.a,-x.b,-x.c⟩
def times (x y : GF27) : GF27 :=
  let c0 := x.a*y.a
  let c1 := x.a*y.b+x.b*y.a
  let c2 := x.a*y.c+x.b*y.b+x.c*y.a
  let c3 := x.b*y.c+x.c*y.b
  let c4 := x.c*y.c
  ⟨c0+c3,c1+c3+c4,c2+c4⟩

def inverseCode (n : ℕ) : ℕ := ([0, 1, 2, 11, 15, 12, 19, 24, 21, 22, 26, 3, 5, 20, 23, 4, 25, 18, 17, 6, 13, 8, 9, 14, 7, 16, 10].getD n 0)
def inverse (x : GF27) : GF27 := elt (inverseCode (code x))

instance : Zero GF27 := ⟨⟨0,0,0⟩⟩
instance : One GF27 := ⟨⟨1,0,0⟩⟩
instance : Add GF27 := ⟨plus⟩
instance : Neg GF27 := ⟨neg⟩
instance : Mul GF27 := ⟨times⟩
instance : Inv GF27 := ⟨inverse⟩

@[simp] theorem add_a (x y : GF27) : (x+y).a=x.a+y.a := rfl
@[simp] theorem add_b (x y : GF27) : (x+y).b=x.b+y.b := rfl
@[simp] theorem add_c (x y : GF27) : (x+y).c=x.c+y.c := rfl
@[simp] theorem neg_a (x : GF27) : (-x).a= -x.a := rfl
@[simp] theorem neg_b (x : GF27) : (-x).b= -x.b := rfl
@[simp] theorem neg_c (x : GF27) : (-x).c= -x.c := rfl
@[simp] theorem zero_a : (0:GF27).a=0 := rfl
@[simp] theorem zero_b : (0:GF27).b=0 := rfl
@[simp] theorem zero_c : (0:GF27).c=0 := rfl
@[simp] theorem one_a : (1:GF27).a=1 := rfl
@[simp] theorem one_b : (1:GF27).b=0 := rfl
@[simp] theorem one_c : (1:GF27).c=0 := rfl
@[simp] theorem mul_a (x y : GF27) : (x*y).a=x.a*y.a+(x.b*y.c+x.c*y.b) := rfl
@[simp] theorem mul_b (x y : GF27) : (x*y).b=x.a*y.b+x.b*y.a+(x.b*y.c+x.c*y.b)+x.c*y.c := rfl
@[simp] theorem mul_c (x y : GF27) : (x*y).c=x.a*y.c+x.b*y.b+x.c*y.a+x.c*y.c := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
instance : Field GF27 := Field.ofMinimalAxioms GF27
  (by intro x y z; apply GF27.ext' <;> simp [add_assoc])
  (by intro x; apply GF27.ext' <;> simp)
  (by intro x; apply GF27.ext' <;> simp)
  (by intro x y z; apply GF27.ext' <;> simp <;> ring)
  (by intro x y; apply GF27.ext' <;> simp <;> ring)
  (by intro x; apply GF27.ext' <;> simp)
  (by decide)
  (by decide)
  (by intro x y z; apply GF27.ext' <;> simp <;> ring)
  (by decide)

theorem field_card : Fintype.card GF27 = 27 := by decide
instance : CharP GF27 3 := (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 3)).mpr (by decide)

abbrev Point := GF27 × GF27 × GF27
abbrev Mat := Fin 3 → Point

def dot (x y : Point) : GF27 := x.1*y.1+x.2.1*y.2.1+x.2.2*y.2.2

def transform (m : Mat) (p : Point) : Point := (dot (m 0) p,dot (m 1) p,dot (m 2) p)

def sub3 : Finset GF27 := {elt 0,elt 1,elt 2}
def sub9 : Finset GF27 := (Finset.range 9).image elt

def baseVectors : Finset Point := sub3 ×ˢ (sub9 ×ˢ sub3)

theorem base_sub3 {x y : GF27} (hx : x∈sub3) (hy : y∈sub3) : x-y∈sub3 := by
  have h : ∀ x y : {z // z∈sub3}, x.val-y.val∈sub3 := by decide
  exact h ⟨x,hx⟩ ⟨y,hy⟩

theorem base_sub9 {x y : GF27} (hx : x∈sub9) (hy : y∈sub9) : x-y∈sub9 := by
  have h : ∀ x y : {z // z∈sub9}, x.val-y.val∈sub9 := by decide
  exact h ⟨x,hx⟩ ⟨y,hy⟩

theorem base_sub {x y : Point} (hx : x∈baseVectors) (hy : y∈baseVectors) : x-y∈baseVectors := by
  simp only [baseVectors,Finset.mem_product] at hx hy ⊢
  exact ⟨base_sub3 hx.1 hy.1,base_sub9 hx.2.1 hy.2.1,base_sub3 hx.2.2 hy.2.2⟩

theorem dot_sub (a x y : Point) : dot a (x-y)=dot a x-dot a y := by
  simp [dot,mul_sub]
  ring

theorem transform_sub (m : Mat) (x y : Point) : transform m (x-y)=transform m x-transform m y := by
  simp [transform,dot_sub]

def rawSet (m : Mat) : Finset Point := baseVectors.image (transform m)

theorem raw_sub (m : Mat) {x y : Point} (hx : x∈rawSet m) (hy : y∈rawSet m) : x-y∈rawSet m := by
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
  exact Finset.mem_image.mpr ⟨u-v,base_sub hu hv,transform_sub m u v⟩

def scale (s : GF27) (x : Point) : Point := (s*x.1,s*x.2.1,s*x.2.2)

def pivot (x : Point) : GF27 := if x.1≠0 then x.1 else if x.2.1≠0 then x.2.1 else x.2.2

def normalize (x : Point) : Point := scale (pivot x)⁻¹ x

def IsNormalized (x : Point) : Prop :=
  x.1=1 ∨ (x.1=0 ∧ x.2.1=1) ∨ (x.1=0 ∧ x.2.1=0 ∧ x.2.2=1)

theorem normalize_normalized (x : Point) (hx : x≠0) : IsNormalized (normalize x) := by
  by_cases h1 : x.1=0
  · by_cases h2 : x.2.1=0
    · have h3 : x.2.2≠0 := by
        intro h3; apply hx; exact Prod.ext h1 (Prod.ext h2 h3)
      simp [IsNormalized,normalize,scale,pivot,h1,h2,h3,inv_mul_cancel₀]
    · simp [IsNormalized,normalize,scale,pivot,h1,h2,inv_mul_cancel₀]
  · simp [IsNormalized,normalize,scale,pivot,h1,inv_mul_cancel₀]

theorem dot_normalize (a x : Point) : dot a (normalize x)=(pivot x)⁻¹ * dot a x := by
  simp [dot,normalize,scale]
  ring

def block (m : Mat) : Finset Point := ((rawSet m).erase 0).image normalize

def Blocking (B : Finset Point) : Prop := ∀ a : Point, a≠0 → ∃ x∈B, dot a x=0

/-- A raw set of more than the field size, closed under subtraction, produces
 a projective blocking set by a single pigeonhole argument. -/
theorem block_is_blocking (m : Mat) (hm : Fintype.card GF27<(rawSet m).card) : Blocking (block m) := by
  intro a _
  have hc : (Finset.univ : Finset GF27).card<(rawSet m).card := by simpa using hm
  obtain ⟨x,hx,y,hy,hxy,he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hc
    (f:=dot a) (fun _ _ => Finset.mem_univ _)
  have hz : x-y≠0 := sub_ne_zero.mpr hxy
  refine ⟨normalize (x-y),Finset.mem_image.mpr ⟨x-y,Finset.mem_erase.mpr ⟨hz,raw_sub m hx hy⟩,rfl⟩,?_⟩
  rw [dot_normalize,dot_sub,he,sub_self,mul_zero]

theorem block_normalized (m : Mat) : ∀ x∈block m, IsNormalized x := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
  exact normalize_normalized y (Finset.mem_erase.mp hy).1

/-- Packed coordinate encodings used only to make the concrete certificates efficient. -/
theorem code_lt (x : GF27) : code x<27 := by
  have h1 := ZMod.val_lt x.a
  have h2 := ZMod.val_lt x.b
  have h3 := ZMod.val_lt x.c
  unfold code
  omega

theorem code_injective : Function.Injective code := by
  intro x y h
  have h1 := ZMod.val_lt x.a
  have h2 := ZMod.val_lt x.b
  have h3 := ZMod.val_lt x.c
  have h4 := ZMod.val_lt y.a
  have h5 := ZMod.val_lt y.b
  have h6 := ZMod.val_lt y.c
  unfold code at h
  apply GF27.ext'
  · apply ZMod.val_injective; omega
  · apply ZMod.val_injective; omega
  · apply ZMod.val_injective; omega

def pointCode (p : Point) : ℕ := 729*code p.1+27*code p.2.1+code p.2.2

theorem pointCode_injective : Function.Injective pointCode := by
  intro x y h
  have h1 := code_lt x.1
  have h2 := code_lt x.2.1
  have h3 := code_lt x.2.2
  have h4 := code_lt y.1
  have h5 := code_lt y.2.1
  have h6 := code_lt y.2.2
  unfold pointCode at h
  apply Prod.ext
  · apply code_injective; omega
  · apply Prod.ext
    · apply code_injective; omega
    · apply code_injective; omega

def matrices : Fin 9 → Mat := ![
  ![(elt 1, elt 0, elt 0), (elt 0, elt 1, elt 0), (elt 0, elt 0, elt 1)],
  ![(elt 2, elt 12, elt 5), (elt 24, elt 15, elt 5), (elt 17, elt 17, elt 1)],
  ![(elt 22, elt 16, elt 8), (elt 7, elt 2, elt 13), (elt 9, elt 11, elt 6)],
  ![(elt 13, elt 19, elt 18), (elt 19, elt 14, elt 1), (elt 0, elt 17, elt 4)],
  ![(elt 18, elt 23, elt 3), (elt 6, elt 25, elt 5), (elt 10, elt 3, elt 23)],
  ![(elt 9, elt 24, elt 5), (elt 20, elt 2, elt 2), (elt 9, elt 10, elt 21)],
  ![(elt 19, elt 13, elt 25), (elt 24, elt 1, elt 13), (elt 5, elt 16, elt 25)],
  ![(elt 16, elt 13, elt 21), (elt 21, elt 13, elt 17), (elt 6, elt 10, elt 7)],
  ![(elt 13, elt 19, elt 20), (elt 14, elt 1, elt 10), (elt 23, elt 10, elt 21)]
]

def expected : Fin 9 → Finset ℕ := ![
  {1, 27, 28, 29, 38, 39, 42, 46, 48, 51, 729, 730, 731, 756, 757, 758, 783, 784, 785, 810, 811, 812, 837, 838, 839, 864, 865, 866, 891, 892, 893, 918, 919, 920, 945, 946, 947},
  {34, 751, 768, 808, 814, 857, 872, 910, 922, 949, 973, 1024, 1029, 1062, 1069, 1071, 1075, 1105, 1112, 1129, 1130, 1131, 1149, 1175, 1195, 1228, 1267, 1275, 1296, 1298, 1313, 1322, 1333, 1372, 1398, 1408, 1442},
  {50, 743, 770, 805, 820, 850, 887, 916, 940, 955, 987, 1008, 1031, 1060, 1099, 1123, 1148, 1182, 1191, 1200, 1206, 1208, 1237, 1259, 1279, 1304, 1306, 1318, 1320, 1334, 1354, 1391, 1406, 1431, 1432, 1437, 1457},
  {35, 755, 773, 791, 816, 863, 886, 906, 927, 928, 932, 937, 970, 989, 1025, 1038, 1070, 1081, 1086, 1093, 1098, 1107, 1139, 1167, 1192, 1194, 1209, 1212, 1232, 1262, 1280, 1303, 1326, 1352, 1403, 1427, 1447},
  {52, 746, 781, 800, 825, 861, 868, 869, 870, 878, 901, 926, 966, 979, 1007, 1034, 1042, 1043, 1045, 1057, 1080, 1116, 1135, 1138, 1146, 1156, 1165, 1190, 1238, 1245, 1295, 1314, 1336, 1361, 1394, 1412, 1451},
  {33, 734, 767, 804, 824, 851, 876, 902, 935, 948, 954, 959, 960, 974, 980, 991, 998, 1006, 1036, 1054, 1084, 1094, 1100, 1103, 1118, 1159, 1162, 1199, 1216, 1266, 1269, 1309, 1345, 1366, 1383, 1405, 1449},
  {41, 753, 778, 798, 830, 843, 874, 917, 923, 963, 972, 1014, 1037, 1072, 1101, 1122, 1134, 1141, 1142, 1151, 1161, 1203, 1227, 1246, 1272, 1310, 1324, 1325, 1339, 1348, 1350, 1357, 1359, 1363, 1384, 1411, 1454},
  {36, 745, 764, 787, 821, 860, 873, 903, 904, 908, 913, 924, 961, 993, 1013, 1047, 1079, 1096, 1128, 1136, 1164, 1168, 1170, 1177, 1213, 1215, 1251, 1287, 1297, 1301, 1305, 1311, 1347, 1370, 1387, 1425, 1450},
  {49, 735, 779, 795, 801, 806, 807, 828, 853, 883, 896, 939, 968, 986, 1005, 1009, 1017, 1019, 1035, 1053, 1102, 1124, 1137, 1179, 1196, 1221, 1268, 1282, 1302, 1307, 1319, 1321, 1330, 1351, 1381, 1419, 1433}
]
/-- Reflect the three coefficients into bounded integers for finite checks. -/
abbrev NPoint := ℕ × ℕ × ℕ
abbrev NMat := Fin 3 → NPoint

def digit₀ (n : ℕ) := n%3
def digit₁ (n : ℕ) := (n/3)%3
def digit₂ (n : ℕ) := n/9

theorem digit₀_code (x : GF27) : digit₀ (code x)=x.a.val := by
  have ha := ZMod.val_lt x.a
  have hb := ZMod.val_lt x.b
  have hc := ZMod.val_lt x.c
  unfold digit₀ code
  omega

theorem digit₁_code (x : GF27) : digit₁ (code x)=x.b.val := by
  have ha := ZMod.val_lt x.a
  have hb := ZMod.val_lt x.b
  have hc := ZMod.val_lt x.c
  unfold digit₁ code
  omega

theorem digit₂_code (x : GF27) : digit₂ (code x)=x.c.val := by
  have ha := ZMod.val_lt x.a
  have hb := ZMod.val_lt x.b
  have hc := ZMod.val_lt x.c
  unfold digit₂ code
  omega

def modAdd (a b : ℕ) := (a+b)%3
def modMul (a b : ℕ) := (a*b)%3
def pack3 (a b c : ℕ) := a+3*b+9*c

def addCode (a b : ℕ) := pack3 (modAdd (digit₀ a) (digit₀ b)) (modAdd (digit₁ a) (digit₁ b)) (modAdd (digit₂ a) (digit₂ b))
def mulCode (a b : ℕ) :=
  let c0 := modMul (digit₀ a) (digit₀ b)
  let c1 := modAdd (modMul (digit₀ a) (digit₁ b)) (modMul (digit₁ a) (digit₀ b))
  let c2 := modAdd (modAdd (modMul (digit₀ a) (digit₂ b)) (modMul (digit₁ a) (digit₁ b))) (modMul (digit₂ a) (digit₀ b))
  let c3 := modAdd (modMul (digit₁ a) (digit₂ b)) (modMul (digit₂ a) (digit₁ b))
  let c4 := modMul (digit₂ a) (digit₂ b)
  pack3 (modAdd c0 c3) (modAdd (modAdd c1 c3) c4) (modAdd c2 c4)

theorem code_add (x y : GF27) : code (x+y)=addCode (code x) (code y) := by
  unfold addCode
  simp only [digit₀_code,digit₁_code,digit₂_code]
  simp [code,pack3,modAdd,ZMod.val_add]

theorem code_mul (x y : GF27) : code (x*y)=mulCode (code x) (code y) := by
  unfold mulCode
  simp only [digit₀_code,digit₁_code,digit₂_code]
  simp [code,pack3,modAdd,modMul,ZMod.val_add,ZMod.val_mul]

theorem code_elt (n : ℕ) (hn : n<27) : code (elt n)=n := by
  simp [code,elt,ZMod.val_natCast]
  omega

theorem inverseCode_lt (n : ℕ) (hn : n<27) : inverseCode n<27 := by
  have hh : ∀ i : Fin 27, inverseCode i.val<27 := by decide
  exact hh ⟨n,hn⟩

theorem code_inv (x : GF27) : code x⁻¹=inverseCode (code x) := by
  change code (elt (inverseCode (code x)))=_
  exact code_elt _ (inverseCode_lt _ (code_lt x))

@[simp] theorem code_zero : code (0:GF27)=0 := rfl

def coordCode (p : Point) : NPoint := (code p.1,code p.2.1,code p.2.2)

theorem coordCode_injective : Function.Injective coordCode := by
  intro x y h
  apply Prod.ext
  · exact code_injective (congrArg Prod.fst h)
  · apply Prod.ext
    · exact code_injective (congrArg (fun p : NPoint => p.2.1) h)
    · exact code_injective (congrArg (fun p : NPoint => p.2.2) h)

def nDot (x y : NPoint) : ℕ := addCode (addCode (mulCode x.1 y.1) (mulCode x.2.1 y.2.1)) (mulCode x.2.2 y.2.2)
def nTransform (m : NMat) (p : NPoint) : NPoint := (nDot (m 0) p,nDot (m 1) p,nDot (m 2) p)

theorem code_dot (x y : Point) : code (dot x y)=nDot (coordCode x) (coordCode y) := by
  simp [dot,nDot,coordCode,code_add,code_mul]

theorem code_transform (m : Mat) (p : Point) : coordCode (transform m p)=nTransform (fun i => coordCode (m i)) (coordCode p) := by
  simp [transform,nTransform,coordCode,code_dot]

def nPivot (p : NPoint) : ℕ := if p.1≠0 then p.1 else if p.2.1≠0 then p.2.1 else p.2.2
def nScale (a : ℕ) (p : NPoint) : NPoint := (mulCode a p.1,mulCode a p.2.1,mulCode a p.2.2)
def nNormalize (p : NPoint) : NPoint := nScale (inverseCode (nPivot p)) p

theorem code_pivot (p : Point) : code (pivot p)=nPivot (coordCode p) := by
  have he (x : GF27) : code x=0 ↔ x=0 := ⟨fun h => code_injective (h.trans code_zero.symm),fun h => h.symm ▸ code_zero⟩
  by_cases h : p.1=0
  · by_cases h' : p.2.1=0 <;> simp [pivot,nPivot,coordCode,h,h',he]
  · simp [pivot,nPivot,coordCode,h,he]

theorem code_scale (a : GF27) (p : Point) : coordCode (scale a p)=nScale (code a) (coordCode p) := by
  simp [scale,nScale,coordCode,code_mul]

theorem code_normalize (p : Point) : coordCode (normalize p)=nNormalize (coordCode p) := by
  rw [normalize,code_scale,code_inv,code_pivot,nNormalize]

def nBase : Finset NPoint := Finset.range 3 ×ˢ (Finset.range 9 ×ˢ Finset.range 3)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem base_code : baseVectors.image coordCode=nBase := by decide

def nRawSet (m : NMat) : Finset NPoint := nBase.image (nTransform m)

theorem raw_code (m : Mat) : (rawSet m).image coordCode=nRawSet (fun i => coordCode (m i)) := by
  rw [rawSet,Finset.image_image,nRawSet,←base_code,Finset.image_image]
  congr 1
  funext p
  exact code_transform m p

def nPack (p : NPoint) : ℕ := 729*p.1+27*p.2.1+p.2.2

def nBlock (m : NMat) : Finset ℕ := ((nRawSet m).erase (0,0,0)).image (nPack ∘ nNormalize)

theorem packed_block (m : Mat) : (block m).image pointCode=nBlock (fun i => coordCode (m i)) := by
  unfold block nBlock
  rw [Finset.image_image,←raw_code,←show coordCode (0:Point)=(0,0,0) from rfl,←Finset.image_erase coordCode_injective,Finset.image_image]
  congr 1
  funext p
  change nPack (coordCode (normalize p))=nPack (nNormalize (coordCode p))
  rw [code_normalize]

def nMatrices : Fin 9 → NMat := ![
  ![(1, 0, 0), (0, 1, 0), (0, 0, 1)],
  ![(2, 12, 5), (24, 15, 5), (17, 17, 1)],
  ![(22, 16, 8), (7, 2, 13), (9, 11, 6)],
  ![(13, 19, 18), (19, 14, 1), (0, 17, 4)],
  ![(18, 23, 3), (6, 25, 5), (10, 3, 23)],
  ![(9, 24, 5), (20, 2, 2), (9, 10, 21)],
  ![(19, 13, 25), (24, 1, 13), (5, 16, 25)],
  ![(16, 13, 21), (21, 13, 17), (6, 10, 7)],
  ![(13, 19, 20), (14, 1, 10), (23, 10, 21)]
]

theorem matrix_code (i : Fin 9) : (fun j => coordCode (matrices i j))=nMatrices i := by
  fin_cases i <;> decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem numeric_raw_card (i : Fin 9) : (nRawSet (nMatrices i)).card=81 := by fin_cases i <;> decide

theorem raw_card (i : Fin 9) : (rawSet (matrices i)).card=81 := by
  rw [←Finset.card_image_of_injective _ coordCode_injective,raw_code,matrix_code]
  exact numeric_raw_card i

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem numeric_block_codes (i : Fin 9) : nBlock (nMatrices i)=expected i := by fin_cases i <;> decide

theorem block_codes (i : Fin 9) : (block (matrices i)).image pointCode=expected i := by
  rw [packed_block,matrix_code]
  exact numeric_block_codes i



theorem expected_card (i : Fin 9) : (expected i).card=37 := by fin_cases i <;> decide

theorem block_card (i : Fin 9) : (block (matrices i)).card=37 := by
  rw [←Finset.card_image_of_injective _ pointCode_injective,block_codes]
  exact expected_card i

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem expected_disjoint : ∀ i j : Fin 9, i≠j → Disjoint (expected i) (expected j) := by decide

theorem block_disjoint (i j : Fin 9) (hij : i≠j) : Disjoint (block (matrices i)) (block (matrices j)) := by
  apply Finset.disjoint_left.mpr
  intro p hp hp'
  have he := expected_disjoint i j hij
  rw [←block_codes,←block_codes] at he
  exact (Finset.disjoint_left.mp he) (Finset.mem_image_of_mem pointCode hp) (Finset.mem_image_of_mem pointCode hp')

theorem blocks_blocking (i : Fin 9) : Blocking (block (matrices i)) := by
  apply block_is_blocking
  rw [field_card,raw_card]
  decide

/-- Normalized vectors are unique representatives of their projective points. -/
theorem pivot_normalized (x : Point) (hx : IsNormalized x) : pivot x=1 := by
  rcases hx with h|⟨h,h'⟩|⟨h,h',h''⟩
  · simp [pivot,h]
  · simp [pivot,h,h']
  · simp [pivot,h,h',h'']

theorem pivot_scale (a : GF27) (ha : a≠0) (x : Point) : pivot (scale a x)=a*pivot x := by
  by_cases h : x.1=0
  · by_cases h' : x.2.1=0 <;> simp [pivot,scale,h,h',ha,mul_eq_zero]
  · simp [pivot,scale,h,ha,mul_eq_zero]

theorem normalized_unique (x y : Point) (hx : IsNormalized x) (hy : IsNormalized y)
    (a : GF27) (ha : a≠0) (he : y=scale a x) : y=x := by
  have hh : a=1 := by
    have h := pivot_normalized y hy
    rw [he,pivot_scale a ha,pivot_normalized x hx,mul_one] at h
    exact h
  simp [he,hh,scale]

/-- Nine pairwise disjoint 37-point blocking sets in the actual projective
 plane over the field of order 27 (represented by normalized vectors). -/
theorem nine_disjoint_blocking_sets :
    ∃ B : Fin 9 → Finset Point, (∀ i, (B i).card=37 ∧ Blocking (B i) ∧ ∀ p∈B i, IsNormalized p) ∧
      (∀ i j, i≠j → Disjoint (B i) (B j)) := by
  exact ⟨fun i => block (matrices i),fun i => ⟨block_card i,blocks_blocking i,block_normalized _⟩,block_disjoint⟩

theorem exists_nine_blocking_sets_order27 :
    ∃ (K : Type) (f : Field K) (ft : Fintype K),
      letI : Field K := f
      letI : Fintype K := ft
      Fintype.card K = 27 ∧ ∃ B : Fin 9 → Finset (K×K×K),
        (∀ i, (B i).card = 37 ∧
          (∀ a : K×K×K, a ≠ 0 → ∃ p ∈ B i, a.1*p.1+a.2.1*p.2.1+a.2.2*p.2.2 = 0) ∧
          ∀ p ∈ B i, p.1=1 ∨ (p.1=0 ∧ p.2.1=1) ∨ (p.1=0 ∧ p.2.1=0 ∧ p.2.2=1)) ∧
        (∀ i j, i ≠ j → Disjoint (B i) (B j)) := by
  exact ⟨GF27, inferInstance, inferInstance, field_card, nine_disjoint_blocking_sets⟩


end DiscreteGeometry.CubicBlocking
