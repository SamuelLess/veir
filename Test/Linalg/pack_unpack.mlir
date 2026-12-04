// RUN: VEIR_ROUNDTRIP
// RUN: %if mlir-min-23 %{ MLIR_ROUNDTRIP %}

// `linalg.pack` tiles its source into its destination, with an optional padding value and outer
// permutation; `linalg.unpack` turns a packed tensor back. Their static tiles are the
// `static_inner_tiles` property, and the operand segments of `linalg.pack` give the padding value.
"builtin.module"() ({
  "func.func"() <{function_type = (tensor<5x6xi32>, i32) -> (tensor<2x3x2x3xi32>, tensor<5x6xi32>, tensor<3x6x2xi32>), sym_name = "main"}> ({
  ^bb0(%x: tensor<5x6xi32>, %pad: i32):
    %d = "tensor.empty"() : () -> tensor<2x3x2x3xi32>
    %p = "linalg.pack"(%x, %d, %pad) <{inner_dims_pos = array<i64: 0, 1>, operandSegmentSizes = array<i32: 1, 1, 1, 0>, outer_dims_perm = array<i64: 1, 0>, static_inner_tiles = array<i64: 2, 3>}> : (tensor<5x6xi32>, tensor<2x3x2x3xi32>, i32) -> tensor<2x3x2x3xi32>
    %u = "linalg.unpack"(%p, %x) <{inner_dims_pos = array<i64: 0, 1>, outer_dims_perm = array<i64: 1, 0>, static_inner_tiles = array<i64: 2, 3>}> : (tensor<2x3x2x3xi32>, tensor<5x6xi32>) -> tensor<5x6xi32>
    %e = "tensor.empty"() : () -> tensor<3x6x2xi32>
    %q = "linalg.pack"(%x, %e, %pad) <{inner_dims_pos = array<i64: 0>, operandSegmentSizes = array<i32: 1, 1, 1, 0>, static_inner_tiles = array<i64: 2>}> : (tensor<5x6xi32>, tensor<3x6x2xi32>, i32) -> tensor<3x6x2xi32>
    "func.return"(%p, %u, %q) : (tensor<2x3x2x3xi32>, tensor<5x6xi32>, tensor<3x6x2xi32>) -> ()
  }) : () -> ()
}) : () -> ()

// CHECK:      %[[P:.*]] = "linalg.pack"(%{{.*}}, %{{.*}}, %{{.*}}) <{"inner_dims_pos" = array<i64: 0, 1>, "operandSegmentSizes" = array<i32: 1, 1, 1, 0>, "outer_dims_perm" = array<i64: 1, 0>, "static_inner_tiles" = array<i64: 2, 3>}> : (tensor<5x6xi32>, tensor<2x3x2x3xi32>, i32) -> tensor<2x3x2x3xi32>
// CHECK-NEXT: "linalg.unpack"(%[[P]], %{{.*}}) <{"inner_dims_pos" = array<i64: 0, 1>, "outer_dims_perm" = array<i64: 1, 0>, "static_inner_tiles" = array<i64: 2, 3>}> : (tensor<2x3x2x3xi32>, tensor<5x6xi32>) -> tensor<5x6xi32>
// CHECK:      "linalg.pack"(%{{.*}}, %{{.*}}, %{{.*}}) <{"inner_dims_pos" = array<i64: 0>, "operandSegmentSizes" = array<i32: 1, 1, 1, 0>, "static_inner_tiles" = array<i64: 2>}> : (tensor<5x6xi32>, tensor<3x6x2xi32>, i32) -> tensor<3x6x2xi32>
