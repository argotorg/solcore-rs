#include <lean/lean.h>

/* Only the comparison executables use the pinned Lean runtime ABI. A shape is
   an actual update produced by this binary, built on the very same initial
   map. Match its code pointer and capture layout. Fail closed on any unknown
   link. Values are read through the final Lean functions, never through C. */

LEAN_EXPORT uint8_t comparison_same(b_lean_obj_arg a, b_lean_obj_arg b) {
    return a == b;
}

static int capture(lean_object *fn, lean_object *needle) {
    int found = -1;
    for (unsigned i = 0; i < lean_closure_num_fixed(fn); ++i) {
        if (lean_closure_get(fn, i) == needle) {
            if (found >= 0) return -1;
            found = (int)i;
        }
    }
    return found;
}

/* Some closures retain the frame containing the previous map. Locate its
   field from the witness object, without relying on a State field offset. */
static int frame_field(lean_object *frame, lean_object *map) {
    if (lean_is_scalar(frame) || !lean_is_ctor(frame)) return -1;
    int found = -1;
    for (unsigned i = 0; i < lean_ctor_num_objs(frame); ++i) {
        if (lean_ctor_get(frame, i) == map) {
            if (found >= 0) return -1;
            found = (int)i;
        }
    }
    return found;
}

static int same_closure(lean_object *a, lean_object *b) {
    return !lean_is_scalar(a) && lean_is_closure(a) && !lean_is_scalar(b) && lean_is_closure(b) &&
           lean_closure_fun(a) == lean_closure_fun(b) &&
           lean_closure_num_fixed(a) == lean_closure_num_fixed(b);
}

/* The deployment witness writes one point over the committed journal. Recover
   that particular journal closure for calibration of its parent capture. */
LEAN_EXPORT lean_obj_res comparison_map_parent(b_lean_obj_arg example, b_lean_obj_arg child) {
    if (lean_is_scalar(child) || !lean_is_closure(child)) return lean_box(0);
    lean_object *parent = NULL;
    for (unsigned i = 0; i < lean_closure_num_fixed(child); ++i) {
        lean_object *f = lean_closure_get(child, i);
        if (same_closure(f, example)) {
            if (parent) return lean_box(0);
            parent = f;
        }
    }
    if (!parent) return lean_box(0);
    lean_inc(parent);
    lean_object *some = lean_alloc_ctor(1, 1, 0);
    lean_ctor_set(some, 0, parent);
    return some;
}

/* Recover the single map wrapped by the empty effects overlay when
   constructing a CREATE deployment witness. */
LEAN_EXPORT lean_obj_res comparison_frame_parent(b_lean_obj_arg base, b_lean_obj_arg frame,
        b_lean_obj_arg witness, b_lean_obj_arg current) {
    if (lean_is_scalar(current) || !lean_is_closure(current) || !same_closure(witness, current))
        return lean_box(0);
    int p = capture(witness, frame), f = frame_field(frame, base);
    if (p < 0 || f < 0) return lean_box(0);
    for (unsigned i = 0; i < lean_closure_num_fixed(witness); ++i)
        if ((int)i != p && lean_closure_get(witness, i) != lean_closure_get(current, i))
            return lean_box(0);
    lean_object *actual = lean_closure_get(current, p);
    if (lean_is_scalar(actual) || !lean_is_ctor(actual) || lean_ctor_num_objs(actual) <= (unsigned)f)
        return lean_box(0);
    lean_object *map = lean_ctor_get(actual, f);
    lean_inc(map);
    lean_object *some = lean_alloc_ctor(1, 1, 0);
    lean_ctor_set(some, 0, map);
    return some;
}

LEAN_EXPORT lean_obj_res comparison_ranges(b_lean_obj_arg base, b_lean_obj_arg current,
                                          b_lean_obj_arg shapes) {
    lean_object *ranges = lean_mk_empty_array();
    while (base != current) {
        if (lean_is_scalar(current) || !lean_is_closure(current)) goto unknown;
        int matched = 0;
        for (size_t i = 0; i < lean_array_size(shapes); ++i) {
            lean_object *shape = lean_array_get_core(shapes, i);
            lean_object *fn = lean_ctor_get(shape, 0);
            lean_object *sampleKey = lean_ctor_get(shape, 1);
            lean_object *sampleBase = base;
            lean_object *override = lean_ctor_get(shape, 4);
            if (!lean_is_scalar(override)) sampleBase = lean_ctor_get(override, 0);
            lean_object *viaFrame = lean_ctor_get(shape, 5);
            lean_object *innerKey = lean_ctor_get(shape, 6);
            int field = -1, prev = -1;
            if (!lean_is_scalar(innerKey)) {
                /* A transfer is two point updates. Recognize either link. */
                lean_object *inner = NULL;
                int link = -1;
                if (lean_is_scalar(fn) || !lean_is_closure(fn)) continue;
                for (unsigned j = 0; j < lean_closure_num_fixed(fn); ++j) {
                    lean_object *f = lean_closure_get(fn, j);
                    if (!lean_is_scalar(f) && lean_is_closure(f) && capture(f, sampleBase) >= 0 &&
                        capture(f, lean_ctor_get(innerKey, 0)) >= 0) {
                        if (inner) { link = -1; break; }
                        inner = f;
                        link = (int)j;
                    }
                }
                if (link < 0) continue;
                if (same_closure(fn, current)) prev = link;
                else {
                    fn = inner;
                    sampleKey = lean_ctor_get(innerKey, 0);
                }
            }
            if (!same_closure(fn, current)) continue;
            if (!lean_is_scalar(viaFrame)) {
                lean_object *sampleFrame = lean_ctor_get(viaFrame, 0);
                prev = capture(fn, sampleFrame);
                field = frame_field(sampleFrame, sampleBase);
                if (field < 0) continue;
            } else if (prev < 0) prev = capture(fn, sampleBase);
            if (prev < 0) continue;
            lean_object *width = lean_ctor_get(shape, 2);
            if (lean_usize_of_nat(width) == 3) {
                /* CALL selects the map in entryAccounts, or its fallback. Calibrate
                   both fields on a delegate call whose two maps are the same. */
                int optional = -1;
                for (unsigned j = 0; j < lean_closure_num_fixed(fn); ++j) {
                    lean_object *opt = lean_closure_get(fn, j);
                    if ((int)j != prev && !lean_is_scalar(opt) && lean_is_ctor(opt) &&
                        lean_obj_tag(opt) == 1 && lean_ctor_num_objs(opt) == 1 &&
                        lean_ctor_get(opt, 0) == sampleBase) {
                        if (optional >= 0) { optional = -1; break; }
                        optional = (int)j;
                    }
                }
                if (optional < 0) continue;
                lean_object *opt = lean_closure_get(current, optional);
                current = lean_is_scalar(opt) ? lean_closure_get(current, prev) : lean_ctor_get(opt, 0);
                matched = 1;
                break;
            } else if (lean_usize_of_nat(width) == 0) {
                /* A finite overlay may change exactly its registered support.
                   Require the witness's other captures, including the effects
                   function, to be identical before using those keys. */
                int same = 1;
                for (unsigned j = 0; j < lean_closure_num_fixed(fn); ++j)
                    if ((int)j != prev && lean_closure_get(fn, j) != lean_closure_get(current, j))
                        same = 0;
                if (!same) continue;
                lean_object *keys = lean_ctor_get(shape, 7);
                while (!lean_is_scalar(keys)) {
                    lean_object *key = lean_ctor_get(keys, 0);
                    lean_object *point = lean_alloc_ctor(0, 2, 0);
                    lean_inc(key);
                    lean_ctor_set(point, 0, key);
                    lean_ctor_set(point, 1, lean_box(1));
                    ranges = lean_array_push(ranges, point);
                    keys = lean_ctor_get(keys, 1);
                }
            } else {
                int key = capture(fn, sampleKey);
                if (key < 0 || key == prev) continue;
                lean_object *keyValue = lean_closure_get(current, key);
                /* Width 2 marks writeBytes. Its list capture tells the exact extent. */
                if (lean_usize_of_nat(width) == 2) {
                    int data = capture(fn, lean_ctor_get(shape, 3));
                    if (data < 0 || data == prev || data == key) continue;
                    size_t n = 0;
                    lean_object *xs = lean_closure_get(current, data);
                    while (!lean_is_scalar(xs)) {
                        ++n;
                        xs = lean_ctor_get(xs, 1);
                    }
                    width = lean_usize_to_nat(n);
                } else lean_inc(width);
                lean_object *range = lean_alloc_ctor(0, 2, 0);
                lean_inc(keyValue);
                lean_ctor_set(range, 0, keyValue);
                lean_ctor_set(range, 1, width);
                ranges = lean_array_push(ranges, range);
            }
            current = lean_closure_get(current, prev);
            if (field >= 0) {
                if (lean_is_scalar(current) || !lean_is_ctor(current) ||
                    lean_ctor_num_objs(current) <= (unsigned)field) goto unknown;
                current = lean_ctor_get(current, field);
            }
            matched = 1;
            break;
        }
        if (!matched) goto unknown;
    }
    lean_object *some = lean_alloc_ctor(1, 1, 0);
    lean_ctor_set(some, 0, ranges);
    return some;
unknown:
    lean_dec(ranges);
    return lean_box(0);
}
