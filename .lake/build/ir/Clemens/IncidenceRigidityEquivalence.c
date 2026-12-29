// Lean compiler output
// Module: Clemens.IncidenceRigidityEquivalence
// Imports: Init Mathlib.Data.Nat.Choose.Basic Mathlib.Tactic.Linarith Mathlib.Tactic.NormNum
#include <lean/lean.h>
#if defined(__clang__)
#pragma clang diagnostic ignored "-Wunused-parameter"
#pragma clang diagnostic ignored "-Wunused-label"
#elif defined(__GNUC__) && !defined(__CLANG__)
#pragma GCC diagnostic ignored "-Wunused-parameter"
#pragma GCC diagnostic ignored "-Wunused-label"
#pragma GCC diagnostic ignored "-Wunused-but-set-variable"
#endif
#ifdef __cplusplus
extern "C" {
#endif
LEAN_EXPORT lean_object* l_ClemensConjecture_Rank2BundleP1_chi(lean_object*);
LEAN_EXPORT lean_object* l_ClemensConjecture_Rank2BundleP1_deg(lean_object*);
static lean_object* l_ClemensConjecture_ambientQuinticSpaceDim___closed__0;
LEAN_EXPORT lean_object* l_ClemensConjecture_h1Line___boxed(lean_object*);
LEAN_EXPORT lean_object* l_ClemensConjecture_h0Line(lean_object*);
LEAN_EXPORT lean_object* l_ClemensConjecture_quinticEvalConditions___boxed(lean_object*);
uint8_t lean_int_dec_le(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ClemensConjecture_ambientQuinticSpaceDim;
static lean_object* l_ClemensConjecture_h0Line___closed__0;
LEAN_EXPORT lean_object* l_ClemensConjecture_Rank2BundleP1_deg___boxed(lean_object*);
lean_object* lean_nat_to_int(lean_object*);
LEAN_EXPORT lean_object* l_ClemensConjecture_h0Line___boxed(lean_object*);
LEAN_EXPORT lean_object* l_ClemensConjecture_Rank2BundleP1_h1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_ClemensConjecture_Rank2BundleP1_chi___boxed(lean_object*);
LEAN_EXPORT lean_object* l_ClemensConjecture_moduliMapSpaceExpDim___boxed(lean_object*);
LEAN_EXPORT lean_object* l_ClemensConjecture_Rank2BundleP1_h0___boxed(lean_object*);
lean_object* lean_int_sub(lean_object*, lean_object*);
static lean_object* l_ClemensConjecture_ambientQuinticSpaceDim___closed__1;
LEAN_EXPORT lean_object* l_ClemensConjecture_Rank2BundleP1_h0(lean_object*);
LEAN_EXPORT lean_object* l_ClemensConjecture_quinticEvalConditions(lean_object*);
LEAN_EXPORT lean_object* l_ClemensConjecture_h1Line(lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ClemensConjecture_Rank2BundleP1_h1(lean_object*);
static lean_object* l_ClemensConjecture_h0Line___closed__1;
lean_object* lean_int_add(lean_object*, lean_object*);
lean_object* l_Nat_fast__choose(lean_object*, lean_object*);
lean_object* lean_int_neg(lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ClemensConjecture_moduliMapSpaceExpDim(lean_object*);
static lean_object* _init_l_ClemensConjecture_ambientQuinticSpaceDim___closed__0() {
_start:
{
lean_object* x_1; lean_object* x_2; lean_object* x_3; 
x_1 = lean_unsigned_to_nat(4u);
x_2 = lean_unsigned_to_nat(9u);
x_3 = l_Nat_fast__choose(x_2, x_1);
return x_3;
}
}
static lean_object* _init_l_ClemensConjecture_ambientQuinticSpaceDim___closed__1() {
_start:
{
lean_object* x_1; lean_object* x_2; lean_object* x_3; 
x_1 = lean_unsigned_to_nat(1u);
x_2 = l_ClemensConjecture_ambientQuinticSpaceDim___closed__0;
x_3 = lean_nat_sub(x_2, x_1);
return x_3;
}
}
static lean_object* _init_l_ClemensConjecture_ambientQuinticSpaceDim() {
_start:
{
lean_object* x_1; 
x_1 = l_ClemensConjecture_ambientQuinticSpaceDim___closed__1;
return x_1;
}
}
LEAN_EXPORT lean_object* l_ClemensConjecture_moduliMapSpaceExpDim(lean_object* x_1) {
_start:
{
lean_object* x_2; lean_object* x_3; lean_object* x_4; lean_object* x_5; lean_object* x_6; lean_object* x_7; lean_object* x_8; lean_object* x_9; 
x_2 = lean_unsigned_to_nat(5u);
x_3 = lean_nat_mul(x_2, x_1);
x_4 = lean_unsigned_to_nat(4u);
x_5 = lean_nat_add(x_3, x_4);
lean_dec(x_3);
x_6 = lean_unsigned_to_nat(3u);
x_7 = lean_nat_add(x_5, x_6);
lean_dec(x_5);
x_8 = lean_unsigned_to_nat(6u);
x_9 = lean_nat_sub(x_7, x_8);
lean_dec(x_7);
return x_9;
}
}
LEAN_EXPORT lean_object* l_ClemensConjecture_moduliMapSpaceExpDim___boxed(lean_object* x_1) {
_start:
{
lean_object* x_2; 
x_2 = l_ClemensConjecture_moduliMapSpaceExpDim(x_1);
lean_dec(x_1);
return x_2;
}
}
LEAN_EXPORT lean_object* l_ClemensConjecture_quinticEvalConditions(lean_object* x_1) {
_start:
{
lean_object* x_2; lean_object* x_3; lean_object* x_4; lean_object* x_5; 
x_2 = lean_unsigned_to_nat(5u);
x_3 = lean_nat_mul(x_2, x_1);
x_4 = lean_unsigned_to_nat(1u);
x_5 = lean_nat_add(x_3, x_4);
lean_dec(x_3);
return x_5;
}
}
LEAN_EXPORT lean_object* l_ClemensConjecture_quinticEvalConditions___boxed(lean_object* x_1) {
_start:
{
lean_object* x_2; 
x_2 = l_ClemensConjecture_quinticEvalConditions(x_1);
lean_dec(x_1);
return x_2;
}
}
static lean_object* _init_l_ClemensConjecture_h0Line___closed__0() {
_start:
{
lean_object* x_1; lean_object* x_2; 
x_1 = lean_unsigned_to_nat(0u);
x_2 = lean_nat_to_int(x_1);
return x_2;
}
}
static lean_object* _init_l_ClemensConjecture_h0Line___closed__1() {
_start:
{
lean_object* x_1; lean_object* x_2; 
x_1 = lean_unsigned_to_nat(1u);
x_2 = lean_nat_to_int(x_1);
return x_2;
}
}
LEAN_EXPORT lean_object* l_ClemensConjecture_h0Line(lean_object* x_1) {
_start:
{
lean_object* x_2; lean_object* x_3; lean_object* x_4; uint8_t x_5; 
x_2 = l_ClemensConjecture_h0Line___closed__0;
x_3 = l_ClemensConjecture_h0Line___closed__1;
x_4 = lean_int_add(x_1, x_3);
x_5 = lean_int_dec_le(x_2, x_4);
if (x_5 == 0)
{
lean_dec(x_4);
return x_2;
}
else
{
return x_4;
}
}
}
LEAN_EXPORT lean_object* l_ClemensConjecture_h0Line___boxed(lean_object* x_1) {
_start:
{
lean_object* x_2; 
x_2 = l_ClemensConjecture_h0Line(x_1);
lean_dec(x_1);
return x_2;
}
}
LEAN_EXPORT lean_object* l_ClemensConjecture_h1Line(lean_object* x_1) {
_start:
{
lean_object* x_2; lean_object* x_3; lean_object* x_4; lean_object* x_5; uint8_t x_6; 
x_2 = l_ClemensConjecture_h0Line___closed__0;
x_3 = lean_int_neg(x_1);
x_4 = l_ClemensConjecture_h0Line___closed__1;
x_5 = lean_int_sub(x_3, x_4);
lean_dec(x_3);
x_6 = lean_int_dec_le(x_2, x_5);
if (x_6 == 0)
{
lean_dec(x_5);
return x_2;
}
else
{
return x_5;
}
}
}
LEAN_EXPORT lean_object* l_ClemensConjecture_h1Line___boxed(lean_object* x_1) {
_start:
{
lean_object* x_2; 
x_2 = l_ClemensConjecture_h1Line(x_1);
lean_dec(x_1);
return x_2;
}
}
LEAN_EXPORT lean_object* l_ClemensConjecture_Rank2BundleP1_deg(lean_object* x_1) {
_start:
{
lean_object* x_2; lean_object* x_3; lean_object* x_4; 
x_2 = lean_ctor_get(x_1, 0);
x_3 = lean_ctor_get(x_1, 1);
x_4 = lean_int_add(x_2, x_3);
return x_4;
}
}
LEAN_EXPORT lean_object* l_ClemensConjecture_Rank2BundleP1_deg___boxed(lean_object* x_1) {
_start:
{
lean_object* x_2; 
x_2 = l_ClemensConjecture_Rank2BundleP1_deg(x_1);
lean_dec(x_1);
return x_2;
}
}
LEAN_EXPORT lean_object* l_ClemensConjecture_Rank2BundleP1_h0(lean_object* x_1) {
_start:
{
lean_object* x_2; lean_object* x_3; lean_object* x_4; lean_object* x_5; lean_object* x_6; 
x_2 = lean_ctor_get(x_1, 0);
x_3 = lean_ctor_get(x_1, 1);
x_4 = l_ClemensConjecture_h0Line(x_2);
x_5 = l_ClemensConjecture_h0Line(x_3);
x_6 = lean_int_add(x_4, x_5);
lean_dec(x_5);
lean_dec(x_4);
return x_6;
}
}
LEAN_EXPORT lean_object* l_ClemensConjecture_Rank2BundleP1_h0___boxed(lean_object* x_1) {
_start:
{
lean_object* x_2; 
x_2 = l_ClemensConjecture_Rank2BundleP1_h0(x_1);
lean_dec(x_1);
return x_2;
}
}
LEAN_EXPORT lean_object* l_ClemensConjecture_Rank2BundleP1_h1(lean_object* x_1) {
_start:
{
lean_object* x_2; lean_object* x_3; lean_object* x_4; lean_object* x_5; lean_object* x_6; 
x_2 = lean_ctor_get(x_1, 0);
x_3 = lean_ctor_get(x_1, 1);
x_4 = l_ClemensConjecture_h1Line(x_2);
x_5 = l_ClemensConjecture_h1Line(x_3);
x_6 = lean_int_add(x_4, x_5);
lean_dec(x_5);
lean_dec(x_4);
return x_6;
}
}
LEAN_EXPORT lean_object* l_ClemensConjecture_Rank2BundleP1_h1___boxed(lean_object* x_1) {
_start:
{
lean_object* x_2; 
x_2 = l_ClemensConjecture_Rank2BundleP1_h1(x_1);
lean_dec(x_1);
return x_2;
}
}
LEAN_EXPORT lean_object* l_ClemensConjecture_Rank2BundleP1_chi(lean_object* x_1) {
_start:
{
lean_object* x_2; lean_object* x_3; lean_object* x_4; 
x_2 = l_ClemensConjecture_Rank2BundleP1_h0(x_1);
x_3 = l_ClemensConjecture_Rank2BundleP1_h1(x_1);
x_4 = lean_int_sub(x_2, x_3);
lean_dec(x_3);
lean_dec(x_2);
return x_4;
}
}
LEAN_EXPORT lean_object* l_ClemensConjecture_Rank2BundleP1_chi___boxed(lean_object* x_1) {
_start:
{
lean_object* x_2; 
x_2 = l_ClemensConjecture_Rank2BundleP1_chi(x_1);
lean_dec(x_1);
return x_2;
}
}
lean_object* initialize_Init(uint8_t builtin, lean_object*);
lean_object* initialize_Mathlib_Data_Nat_Choose_Basic(uint8_t builtin, lean_object*);
lean_object* initialize_Mathlib_Tactic_Linarith(uint8_t builtin, lean_object*);
lean_object* initialize_Mathlib_Tactic_NormNum(uint8_t builtin, lean_object*);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Clemens_IncidenceRigidityEquivalence(uint8_t builtin, lean_object* w) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Mathlib_Data_Nat_Choose_Basic(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Mathlib_Tactic_Linarith(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Mathlib_Tactic_NormNum(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_ClemensConjecture_ambientQuinticSpaceDim___closed__0 = _init_l_ClemensConjecture_ambientQuinticSpaceDim___closed__0();
lean_mark_persistent(l_ClemensConjecture_ambientQuinticSpaceDim___closed__0);
l_ClemensConjecture_ambientQuinticSpaceDim___closed__1 = _init_l_ClemensConjecture_ambientQuinticSpaceDim___closed__1();
lean_mark_persistent(l_ClemensConjecture_ambientQuinticSpaceDim___closed__1);
l_ClemensConjecture_ambientQuinticSpaceDim = _init_l_ClemensConjecture_ambientQuinticSpaceDim();
lean_mark_persistent(l_ClemensConjecture_ambientQuinticSpaceDim);
l_ClemensConjecture_h0Line___closed__0 = _init_l_ClemensConjecture_h0Line___closed__0();
lean_mark_persistent(l_ClemensConjecture_h0Line___closed__0);
l_ClemensConjecture_h0Line___closed__1 = _init_l_ClemensConjecture_h0Line___closed__1();
lean_mark_persistent(l_ClemensConjecture_h0Line___closed__1);
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif
