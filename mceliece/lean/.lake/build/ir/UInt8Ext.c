// Lean compiler output
// Module: UInt8Ext
// Imports: public import Init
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
lean_object* l_List_lengthTR___redArg(lean_object*);
LEAN_EXPORT lean_object* lp_mceliece_UInt64_toHex___boxed(lean_object*);
LEAN_EXPORT lean_object* lp_mceliece_List_mapTR_loop___at___00UInt8_toHex_spec__0(lean_object*, lean_object*);
uint32_t l_Char_toUpper(uint32_t);
lean_object* lean_string_mk(lean_object*);
lean_object* lean_uint64_to_nat(uint64_t);
lean_object* l_List_replicateTR___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_mceliece_UInt64_toHex(uint64_t);
lean_object* lean_nat_land(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_mceliece_UInt8_toHex___boxed__const__1;
lean_object* l_List_appendTR___redArg(lean_object*, lean_object*);
lean_object* l_Nat_toDigits(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_mceliece_UInt8_testBit___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_mceliece_UInt8_testBit(uint8_t, lean_object*);
lean_object* lean_nat_shiftl(lean_object*, lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_mceliece_UInt64_toHex___boxed__const__1;
LEAN_EXPORT lean_object* lp_mceliece_UInt8_toHex(uint8_t);
lean_object* lean_uint8_to_nat(uint8_t);
LEAN_EXPORT lean_object* lp_mceliece_UInt8_toHex___boxed(lean_object*);
LEAN_EXPORT uint8_t lp_mceliece_UInt8_testBit(uint8_t x_1, lean_object* x_2) {
_start:
{
lean_object* x_3; lean_object* x_4; lean_object* x_5; lean_object* x_6; uint8_t x_7; 
x_3 = lean_unsigned_to_nat(1u);
x_4 = lean_nat_shiftl(x_3, x_2);
x_5 = lean_uint8_to_nat(x_1);
x_6 = lean_nat_land(x_5, x_4);
x_7 = lean_nat_dec_eq(x_6, x_4);
lean_dec(x_4);
lean_dec(x_6);
return x_7;
}
}
LEAN_EXPORT lean_object* lp_mceliece_UInt8_testBit___boxed(lean_object* x_1, lean_object* x_2) {
_start:
{
uint8_t x_3; uint8_t x_4; lean_object* x_5; 
x_3 = lean_unbox(x_1);
x_4 = lp_mceliece_UInt8_testBit(x_3, x_2);
lean_dec(x_2);
x_5 = lean_box(x_4);
return x_5;
}
}
LEAN_EXPORT lean_object* lp_mceliece_List_mapTR_loop___at___00UInt8_toHex_spec__0(lean_object* x_1, lean_object* x_2) {
_start:
{
if (lean_obj_tag(x_1) == 0)
{
lean_object* x_3; 
x_3 = l_List_reverse___redArg(x_2);
return x_3;
}
else
{
uint8_t x_4; 
x_4 = !lean_is_exclusive(x_1);
if (x_4 == 0)
{
lean_object* x_5; lean_object* x_6; uint32_t x_7; uint32_t x_8; lean_object* x_9; 
x_5 = lean_ctor_get(x_1, 0);
x_6 = lean_ctor_get(x_1, 1);
x_7 = lean_unbox_uint32(x_5);
lean_dec(x_5);
x_8 = l_Char_toUpper(x_7);
x_9 = lean_box_uint32(x_8);
lean_ctor_set(x_1, 1, x_2);
lean_ctor_set(x_1, 0, x_9);
{
lean_object* _tmp_0 = x_6;
lean_object* _tmp_1 = x_1;
x_1 = _tmp_0;
x_2 = _tmp_1;
}
goto _start;
}
else
{
lean_object* x_11; lean_object* x_12; uint32_t x_13; uint32_t x_14; lean_object* x_15; lean_object* x_16; 
x_11 = lean_ctor_get(x_1, 0);
x_12 = lean_ctor_get(x_1, 1);
lean_inc(x_12);
lean_inc(x_11);
lean_dec(x_1);
x_13 = lean_unbox_uint32(x_11);
lean_dec(x_11);
x_14 = l_Char_toUpper(x_13);
x_15 = lean_box_uint32(x_14);
x_16 = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(x_16, 0, x_15);
lean_ctor_set(x_16, 1, x_2);
x_1 = x_12;
x_2 = x_16;
goto _start;
}
}
}
}
static lean_object* _init_lp_mceliece_UInt8_toHex___boxed__const__1() {
_start:
{
uint32_t x_1; lean_object* x_2; 
x_1 = 48;
x_2 = lean_box_uint32(x_1);
return x_2;
}
}
LEAN_EXPORT lean_object* lp_mceliece_UInt8_toHex(uint8_t x_1) {
_start:
{
lean_object* x_2; lean_object* x_3; lean_object* x_4; lean_object* x_5; lean_object* x_6; lean_object* x_7; lean_object* x_8; lean_object* x_9; lean_object* x_10; lean_object* x_11; lean_object* x_12; lean_object* x_13; 
x_2 = lean_unsigned_to_nat(16u);
x_3 = lean_uint8_to_nat(x_1);
x_4 = l_Nat_toDigits(x_2, x_3);
x_5 = lean_box(0);
x_6 = lp_mceliece_List_mapTR_loop___at___00UInt8_toHex_spec__0(x_4, x_5);
x_7 = lean_unsigned_to_nat(2u);
x_8 = l_List_lengthTR___redArg(x_6);
x_9 = lean_nat_sub(x_7, x_8);
lean_dec(x_8);
x_10 = lp_mceliece_UInt8_toHex___boxed__const__1;
x_11 = l_List_replicateTR___redArg(x_9, x_10);
x_12 = l_List_appendTR___redArg(x_11, x_6);
x_13 = lean_string_mk(x_12);
return x_13;
}
}
LEAN_EXPORT lean_object* lp_mceliece_UInt8_toHex___boxed(lean_object* x_1) {
_start:
{
uint8_t x_2; lean_object* x_3; 
x_2 = lean_unbox(x_1);
x_3 = lp_mceliece_UInt8_toHex(x_2);
return x_3;
}
}
static lean_object* _init_lp_mceliece_UInt64_toHex___boxed__const__1() {
_start:
{
uint32_t x_1; lean_object* x_2; 
x_1 = 48;
x_2 = lean_box_uint32(x_1);
return x_2;
}
}
LEAN_EXPORT lean_object* lp_mceliece_UInt64_toHex(uint64_t x_1) {
_start:
{
lean_object* x_2; lean_object* x_3; lean_object* x_4; lean_object* x_5; lean_object* x_6; lean_object* x_7; lean_object* x_8; lean_object* x_9; lean_object* x_10; 
x_2 = lean_unsigned_to_nat(16u);
x_3 = lean_uint64_to_nat(x_1);
x_4 = l_Nat_toDigits(x_2, x_3);
x_5 = l_List_lengthTR___redArg(x_4);
x_6 = lean_nat_sub(x_2, x_5);
lean_dec(x_5);
x_7 = lp_mceliece_UInt64_toHex___boxed__const__1;
x_8 = l_List_replicateTR___redArg(x_6, x_7);
x_9 = l_List_appendTR___redArg(x_8, x_4);
x_10 = lean_string_mk(x_9);
return x_10;
}
}
LEAN_EXPORT lean_object* lp_mceliece_UInt64_toHex___boxed(lean_object* x_1) {
_start:
{
uint64_t x_2; lean_object* x_3; 
x_2 = lean_unbox_uint64(x_1);
lean_dec(x_1);
x_3 = lp_mceliece_UInt64_toHex(x_2);
return x_3;
}
}
lean_object* initialize_Init(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_mceliece_UInt8Ext(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
lp_mceliece_UInt8_toHex___boxed__const__1 = _init_lp_mceliece_UInt8_toHex___boxed__const__1();
lean_mark_persistent(lp_mceliece_UInt8_toHex___boxed__const__1);
lp_mceliece_UInt64_toHex___boxed__const__1 = _init_lp_mceliece_UInt64_toHex___boxed__const__1();
lean_mark_persistent(lp_mceliece_UInt64_toHex___boxed__const__1);
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif
