#include <lean/lean.h>

/* Evm.State.storage is a function. Recognize the native closures made by the
 * actual sstore in this build, using one real update as a witness. Never walk
 * another closure shape. Lean reads the resulting values through final.storage.
 * All inputs are borrowed and the output array owns each retained key. */
LEAN_EXPORT lean_obj_res solcore_probe_storage_keys(
    b_lean_obj_arg initial, b_lean_obj_arg final, b_lean_obj_arg witness,
    b_lean_obj_arg witness_key, b_lean_obj_arg witness_value) {
    lean_object *keys = lean_mk_empty_array();
    if (initial != final) {
        if (lean_is_scalar(witness) || !lean_is_closure(witness) ||
            lean_closure_num_fixed(witness) != 3)
            goto unknown;

        unsigned prev = 3, key = 3, value = 3;
        for (unsigned i = 0; i < 3; ++i) {
            lean_object *field = lean_closure_get(witness, i);
            if (field == initial) prev = i;
            if (field == witness_key) key = i;
            if (field == witness_value) value = i;
        }
        if (prev == 3 || key == 3 || value == 3 || key == value ||
            prev == key || prev == value)
            goto unknown;

        while (final != initial) {
            if (lean_is_scalar(final) || !lean_is_closure(final) ||
                lean_closure_fun(final) != lean_closure_fun(witness) ||
                lean_closure_num_fixed(final) != 3)
                goto unknown;
            lean_object *slot = lean_closure_get(final, key);
            lean_inc(slot);
            keys = lean_array_push(keys, slot);
            final = lean_closure_get(final, prev);
        }
    }
    lean_object *some = lean_alloc_ctor(1, 1, 0);
    lean_ctor_set(some, 0, keys);
    return some;

unknown:
    lean_dec(keys);
    return lean_box(0);
}
