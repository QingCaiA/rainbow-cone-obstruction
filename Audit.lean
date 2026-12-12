import Rainbow
import Lean

open Lean
set_option pp.funBinderTypes true

#print Rainbow.pairs
#print Rainbow.mass
#print Rainbow.Graph.Copy
#print Rainbow.Graph.Universal
#print Rainbow.Matches
#print Rainbow.cubeScale
#print Rainbow.Graph.Connected
#print Rainbow.Graph.HasCycle
#print Rainbow.Graph.Split
#print Rainbow.Graph.DegeneracyTwo
#print Rainbow.Graph.OrderedSplit
#print Rainbow.Graph.twiceEdges
#print Rainbow.SmallTrees.TwoTree
#print Rainbow.SmallTrees.Iso
#print Rainbow.Gem.square
#print Rainbow.Book.adj
#print Rainbow.Book.arc
#print Rainbow.Book.paint
#print Rainbow.Nested.stripe
#print Rainbow.Cone.Pattern
#print Rainbow.Cone.Centre
#print Rainbow.Cone.Linear
#print Rainbow.Cone.AtMostLinear
#print Rainbow.Cone.BeyondLinear
#print Rainbow.Cone.Fits
#print Rainbow.Cone.subdiv
#print Rainbow.Cone.Bridge.X
#print Rainbow.Cone.Bridge.spine
#print Rainbow.Cone.Bridge.edge
#print Rainbow.Cone.Bridge.embed
#print Rainbow.Graph.BranchedBook
#print Rainbow.Graph.Branches

-- Bridge.lean
#check Rainbow.Cone.Bridge.sym
#print axioms Rainbow.Cone.Bridge.sym
#check Rainbow.Cone.Bridge.loop
#print axioms Rainbow.Cone.Bridge.loop
#check Rainbow.Cone.Bridge.single_edge
#print axioms Rainbow.Cone.Bridge.single_edge
#check Rainbow.Cone.Bridge.size
#print axioms Rainbow.Cone.Bridge.size
#check Rainbow.Cone.Bridge.attachment
#print axioms Rainbow.Cone.Bridge.attachment
#check Rainbow.Cone.Bridge.five
#print axioms Rainbow.Cone.Bridge.five
#check Rainbow.Cone.Bridge.linear
#print axioms Rainbow.Cone.Bridge.linear
#check Rainbow.Cone.Bridge.ordered
#print axioms Rainbow.Cone.Bridge.ordered
#check Rainbow.Cone.Bridge.degeneracy
#print axioms Rainbow.Cone.Bridge.degeneracy
#check Rainbow.Cone.Bridge.connected
#print axioms Rainbow.Cone.Bridge.connected

-- Completion.lean
#check Rainbow.Cone.small_cover
#print axioms Rainbow.Cone.small_cover
#check Rainbow.Cone.completion
#print axioms Rainbow.Cone.completion

-- Five.lean
#check Rainbow.Cone.sub_simple
#print axioms Rainbow.Cone.sub_simple
#check Rainbow.Cone.sub_count
#print axioms Rainbow.Cone.sub_count
#check Rainbow.Cone.sub_no
#print axioms Rainbow.Cone.sub_no
#check Rainbow.Cone.sub_linear
#print axioms Rainbow.Cone.sub_linear
#check Rainbow.Cone.ordered_certificate
#print axioms Rainbow.Cone.ordered_certificate
#check Rainbow.Cone.sub_ordered
#print axioms Rainbow.Cone.sub_ordered
#check Rainbow.Cone.sub_degeneracy
#print axioms Rainbow.Cone.sub_degeneracy
#check Rainbow.Cone.sub_connected
#print axioms Rainbow.Cone.sub_connected

-- Forcing.lean
#check Rainbow.Cone.pattern_of_copy
#print axioms Rainbow.Cone.pattern_of_copy
#check Rainbow.Cone.simultaneous
#print axioms Rainbow.Cone.simultaneous
#check Rainbow.Cone.exclude
#print axioms Rainbow.Cone.exclude
#check Rainbow.Cone.threshold
#print axioms Rainbow.Cone.threshold
#check Rainbow.Cone.noncone
#print axioms Rainbow.Cone.noncone

-- Minimum.lean
#check Rainbow.Cone.Linear.upper
#print axioms Rainbow.Cone.Linear.upper
#check Rainbow.Cone.BeyondLinear.excludes
#print axioms Rainbow.Cone.BeyondLinear.excludes
#check Rainbow.Cone.Fits.restrict
#print axioms Rainbow.Cone.Fits.restrict
#check Rainbow.Cone.past
#print axioms Rainbow.Cone.past
#check Rainbow.Cone.small_gap
#print axioms Rainbow.Cone.small_gap
#check Rainbow.Cone.covered
#print axioms Rainbow.Cone.covered
#check Rainbow.Cone.iso_linear
#print axioms Rainbow.Cone.iso_linear
#check Rainbow.Cone.minimum
#print axioms Rainbow.Cone.minimum
#check Rainbow.Cone.below_five
#print axioms Rainbow.Cone.below_five

-- Nested.lean
#check Rainbow.Nested.allocate
#print axioms Rainbow.Nested.allocate

-- Obstruction.lean
#check Rainbow.Cone.Pattern.restrict
#print axioms Rainbow.Cone.Pattern.restrict
#check Rainbow.Cone.obstruction
#print axioms Rainbow.Cone.obstruction

-- OneLink.lean
#check Rainbow.Cone.Bridge.book
#print axioms Rainbow.Cone.Bridge.book
#check Rainbow.Cone.Bridge.peak
#print axioms Rainbow.Cone.Bridge.peak
#check Rainbow.Cone.Bridge.leaf_book
#print axioms Rainbow.Cone.Bridge.leaf_book
#check Rainbow.Cone.Bridge.middle
#print axioms Rainbow.Cone.Bridge.middle
#check Rainbow.Cone.Bridge.fixed_gap
#print axioms Rainbow.Cone.Bridge.fixed_gap

-- Saturation.lean
#check Rainbow.Cone.saturation
#print axioms Rainbow.Cone.saturation

-- Trees.lean
#check Rainbow.Cone.tree_count
#print axioms Rainbow.Cone.tree_count
#check Rainbow.Cone.tree_linear
#print axioms Rainbow.Cone.tree_linear
#check Rainbow.Cone.tree_small
#print axioms Rainbow.Cone.tree_small
#check Rainbow.Cone.path_linear
#print axioms Rainbow.Cone.path_linear
#check Rainbow.Cone.six_ordered
#print axioms Rainbow.Cone.six_ordered
#check Rainbow.Cone.six
#print axioms Rainbow.Cone.six

-- Allocate.lean
#check Rainbow.Gem.allocate
#print axioms Rainbow.Gem.allocate

-- AnyBudget.lean
#check Rainbow.any_budget
#print axioms Rainbow.any_budget

-- Assembly.lean
#check Rainbow.Gem.exact_bill
#print axioms Rainbow.Gem.exact_bill
#check Rainbow.Gem.thin_split
#print axioms Rainbow.Gem.thin_split
#check Rainbow.Gem.sizes
#print axioms Rainbow.Gem.sizes
#check Rainbow.Gem.base_case
#print axioms Rainbow.Gem.base_case

-- Basic.lean

-- BookGraph.lean
#check Rainbow.Book.simple
#print axioms Rainbow.Book.simple
#check Rainbow.Book.diamond_graph
#print axioms Rainbow.Book.diamond_graph
#check Rainbow.Book.from_pack
#print axioms Rainbow.Book.from_pack
#check Rainbow.Book.to_page
#print axioms Rainbow.Book.to_page
#check Rainbow.Book.page_ring
#print axioms Rainbow.Book.page_ring

-- BookLower.lean
#check Rainbow.Book.book_bound
#print axioms Rainbow.Book.book_bound
#check Rainbow.Book.book_witness
#print axioms Rainbow.Book.book_witness

-- BookUpper.lean
#check Rainbow.Book.grow
#print axioms Rainbow.Book.grow
#check Rainbow.Book.every_order
#print axioms Rainbow.Book.every_order
#check Rainbow.Book.parameters
#print axioms Rainbow.Book.parameters
#check Rainbow.Book.all_books
#print axioms Rainbow.Book.all_books
#check Rainbow.Book.books
#print axioms Rainbow.Book.books

-- BranchedBooks.lean
#check Rainbow.Graph.BranchedBook.restrict
#print axioms Rainbow.Graph.BranchedBook.restrict
#check Rainbow.Graph.branches_witness
#print axioms Rainbow.Graph.branches_witness
#check Rainbow.Graph.branches_order
#print axioms Rainbow.Graph.branches_order

-- Branches.lean
#check Rainbow.Graph.extend_core
#print axioms Rainbow.Graph.extend_core

-- Budget.lean
#check Rainbow.scale_large
#print axioms Rainbow.scale_large
#check Rainbow.budget_of_divisors
#print axioms Rainbow.budget_of_divisors
#check Rainbow.eventual_budget
#print axioms Rainbow.eventual_budget
#check Rainbow.square_budget
#print axioms Rainbow.square_budget
#check Rainbow.strong_budget
#print axioms Rainbow.strong_budget

-- Charges.lean
#check Rainbow.Book.mass_eq
#print axioms Rainbow.Book.mass_eq
#check Rainbow.Book.twice_forward
#print axioms Rainbow.Book.twice_forward
#check Rainbow.Book.internal
#print axioms Rainbow.Book.internal
#check Rainbow.Book.total_price
#print axioms Rainbow.Book.total_price
#check Rainbow.Book.price_cap
#print axioms Rainbow.Book.price_cap
#check Rainbow.Book.star_price
#print axioms Rainbow.Book.star_price

-- Consequences.lean
#check Rainbow.Gem.five_suffices
#print axioms Rainbow.Gem.five_suffices
#check Rainbow.Gem.local_order
#print axioms Rainbow.Gem.local_order
#check Rainbow.Gem.tree_separation
#print axioms Rainbow.Gem.tree_separation

-- Counts.lean
#check Rainbow.mem_pairs
#print axioms Rainbow.mem_pairs
#check Rainbow.mem_nbr
#print axioms Rainbow.mem_nbr
#check Rainbow.mass_mono
#print axioms Rainbow.mass_mono
#check Rainbow.Caps.sub
#print axioms Rainbow.Caps.sub
#check Rainbow.mass_sum
#print axioms Rainbow.mass_sum
#check Rainbow.mass_le
#print axioms Rainbow.mass_le
#check Rainbow.mass_bound
#print axioms Rainbow.mass_bound
#check Rainbow.mass_rows
#print axioms Rainbow.mass_rows
#check Rainbow.across
#print axioms Rainbow.across
#check Rainbow.degree_bound
#print axioms Rainbow.degree_bound
#check Rainbow.mass_drop
#print axioms Rainbow.mass_drop
#check Rainbow.remove_loss
#print axioms Rainbow.remove_loss

-- Criteria.lean

-- DeepBook.lean
#check Rainbow.Book.force_on
#print axioms Rainbow.Book.force_on
#check Rainbow.Book.deep_witness
#print axioms Rainbow.Book.deep_witness

-- Delete.lean
#check Rainbow.charge
#print axioms Rainbow.charge
#check Rainbow.square_delete
#print axioms Rainbow.square_delete
#check Rainbow.forbidden_clean
#print axioms Rainbow.forbidden_clean
#check Rainbow.find_red
#print axioms Rainbow.find_red
#check Rainbow.cycle_delete
#print axioms Rainbow.cycle_delete

-- Diamond.lean
#check Rainbow.Book.book_upper
#print axioms Rainbow.Book.book_upper
#check Rainbow.Book.quotas
#print axioms Rainbow.Book.quotas
#check Rainbow.Book.diamond_witness
#print axioms Rainbow.Book.diamond_witness
#check Rainbow.Book.diamond
#print axioms Rainbow.Book.diamond

-- DiamondBound.lean
#check Rainbow.Book.local_bound
#print axioms Rainbow.Book.local_bound
#check Rainbow.Book.diamond_bound
#print axioms Rainbow.Book.diamond_bound

-- DiamondStep.lean
#check Rainbow.Book.union_cost
#print axioms Rainbow.Book.union_cost
#check Rainbow.Book.Grid.cost
#print axioms Rainbow.Book.Grid.cost
#check Rainbow.Book.Grid.disjoint_sides
#print axioms Rainbow.Book.Grid.disjoint_sides
#check Rainbow.Book.Grid.free_tip
#print axioms Rainbow.Book.Grid.free_tip
#check Rainbow.Book.Grid.compare_edges
#print axioms Rainbow.Book.Grid.compare_edges
#check Rainbow.Book.Grid.impossible
#print axioms Rainbow.Book.Grid.impossible
#check Rainbow.Book.delete_step
#print axioms Rainbow.Book.delete_step

-- Embed.lean
#check Rainbow.layer_nested
#print axioms Rainbow.layer_nested
#check Rainbow.layer_sub
#print axioms Rainbow.layer_sub
#check Rainbow.layer_next
#print axioms Rainbow.layer_next
#check Rainbow.place_forest
#print axioms Rainbow.place_forest
#check Rainbow.layer_mass
#print axioms Rainbow.layer_mass
#check Rainbow.layer_supply
#print axioms Rainbow.layer_supply
#check Rainbow.embed_pseudoforest
#print axioms Rainbow.embed_pseudoforest

-- EmbedDefs.lean
#check Rainbow.ring_next
#print axioms Rainbow.ring_next
#check Rainbow.Rings.info
#print axioms Rainbow.Rings.info
#check Rainbow.ForestOver.info
#print axioms Rainbow.ForestOver.info
#check Rainbow.ForestOver.mono
#print axioms Rainbow.ForestOver.mono
#check Rainbow.one_ring
#print axioms Rainbow.one_ring

-- EmbedGraph.lean
#check Rainbow.Graph.degree_two
#print axioms Rainbow.Graph.degree_two
#check Rainbow.Graph.find_cycle
#print axioms Rainbow.Graph.find_cycle
#check Rainbow.Graph.Circuit.sub
#print axioms Rainbow.Graph.Circuit.sub
#check Rainbow.Graph.Circuit.arc
#print axioms Rainbow.Graph.Circuit.arc
#check Rainbow.Graph.Circuit.two
#print axioms Rainbow.Graph.Circuit.two
#check Rainbow.Graph.Circuit.neighbors
#print axioms Rainbow.Graph.Circuit.neighbors
#check Rainbow.Graph.Circuit.exhaust
#print axioms Rainbow.Graph.Circuit.exhaust
#check Rainbow.Graph.Circuit.avoid
#print axioms Rainbow.Graph.Circuit.avoid
#check Rainbow.Graph.orient_regular
#print axioms Rainbow.Graph.orient_regular
#check Rainbow.Graph.orient
#print axioms Rainbow.Graph.orient
#check Rainbow.Graph.oriented
#print axioms Rainbow.Graph.oriented

-- EmbedRings.lean
#check Rainbow.cyclic_copy_ring
#print axioms Rainbow.cyclic_copy_ring
#check Rainbow.RingSupply.spare
#print axioms Rainbow.RingSupply.spare
#check Rainbow.tint_eq
#print axioms Rainbow.tint_eq
#check Rainbow.place_rings
#print axioms Rainbow.place_rings

-- Exact.lean
#check Rainbow.Book.exact_host
#print axioms Rainbow.Book.exact_host
#check Rainbow.Book.rename
#print axioms Rainbow.Book.rename
#check Rainbow.Book.base_host
#print axioms Rainbow.Book.base_host

-- ExtendThin.lean
#check Rainbow.Gem.any_larger
#print axioms Rainbow.Gem.any_larger

-- FanBudget.lean
#check Rainbow.cubeScale_pow
#print axioms Rainbow.cubeScale_pow
#check Rainbow.book_budget
#print axioms Rainbow.book_budget

-- Finite.lean
#check Rainbow.square_bound
#print axioms Rainbow.square_bound
#check Rainbow.square
#print axioms Rainbow.square
#check Rainbow.cycle_bound
#print axioms Rainbow.cycle_bound
#check Rainbow.bound_mono
#print axioms Rainbow.bound_mono
#check Rainbow.protected_ring
#print axioms Rainbow.protected_ring
#check Rainbow.force
#print axioms Rainbow.force

-- Frame.lean
#check Rainbow.Book.Frame.pos
#print axioms Rainbow.Book.Frame.pos
#check Rainbow.Book.Frame.sp
#print axioms Rainbow.Book.Frame.sp
#check Rainbow.Book.Frame.shortD
#print axioms Rainbow.Book.Frame.shortD
#check Rainbow.Book.Frame.shortJ
#print axioms Rainbow.Book.Frame.shortJ
#check Rainbow.Book.Frame.large_cap
#print axioms Rainbow.Book.Frame.large_cap
#check Rainbow.Book.Frame.nr
#print axioms Rainbow.Book.Frame.nr
#check Rainbow.Book.Frame.exceptions
#print axioms Rainbow.Book.Frame.exceptions
#check Rainbow.Book.Frame.dim
#print axioms Rainbow.Book.Frame.dim
#check Rainbow.Book.Frame.total
#print axioms Rainbow.Book.Frame.total
#check Rainbow.Book.Frame.enough
#print axioms Rainbow.Book.Frame.enough

-- GemDegree.lean
#check Rainbow.Gem.few_light
#print axioms Rainbow.Gem.few_light
#check Rainbow.Gem.small_row
#print axioms Rainbow.Gem.small_row
#check Rainbow.Gem.bright_size
#print axioms Rainbow.Gem.bright_size

-- GemLayers.lean
#check Rainbow.Gem.layers
#print axioms Rainbow.Gem.layers

-- GemLower.lean
#check Rainbow.Gem.gem_bound
#print axioms Rainbow.Gem.gem_bound
#check Rainbow.Gem.gem_witness
#print axioms Rainbow.Gem.gem_witness

-- Graph.lean
#check Rainbow.Graph.copy_iff
#print axioms Rainbow.Graph.copy_iff
#check Rainbow.Graph.universal_iff
#print axioms Rainbow.Graph.universal_iff
#check Rainbow.Graph.threshold
#print axioms Rainbow.Graph.threshold
#check Rainbow.Graph.edge_insert
#print axioms Rainbow.Graph.edge_insert
#check Rainbow.Graph.connected_sparse
#print axioms Rainbow.Graph.connected_sparse
#check Rainbow.Graph.dense_cycle
#print axioms Rainbow.Graph.dense_cycle
#check Rainbow.Graph.unicyclic_threshold
#print axioms Rainbow.Graph.unicyclic_threshold

-- Grid.lean
#check Rainbow.Book.select_grid
#print axioms Rainbow.Book.select_grid
#check Rainbow.Book.Grid.left
#print axioms Rainbow.Book.Grid.left
#check Rainbow.Book.Grid.tip
#print axioms Rainbow.Book.Grid.tip
#check Rainbow.Book.Grid.right
#print axioms Rainbow.Book.Grid.right
#check Rainbow.Book.Grid.apart
#print axioms Rainbow.Book.Grid.apart
#check Rainbow.Book.Grid.color
#print axioms Rainbow.Book.Grid.color
#check Rainbow.Book.Grid.red
#print axioms Rainbow.Book.Grid.red
#check Rainbow.Book.Grid.light
#print axioms Rainbow.Book.Grid.light
#check Rainbow.Book.Grid.columns
#print axioms Rainbow.Book.Grid.columns
#check Rainbow.Book.Grid.lift_left
#print axioms Rainbow.Book.Grid.lift_left
#check Rainbow.Book.Grid.lift_right
#print axioms Rainbow.Book.Grid.lift_right
#check Rainbow.Book.Grid.repeat_color
#print axioms Rainbow.Book.Grid.repeat_color

-- GridCosts.lean
#check Rainbow.Book.Grid.units
#print axioms Rainbow.Book.Grid.units
#check Rainbow.Book.Grid.deviation
#print axioms Rainbow.Book.Grid.deviation
#check Rainbow.Book.Grid.red_again
#print axioms Rainbow.Book.Grid.red_again
#check Rainbow.Book.Grid.spine_red
#print axioms Rainbow.Book.Grid.spine_red
#check Rainbow.Book.Grid.thin_cost
#print axioms Rainbow.Book.Grid.thin_cost
#check Rainbow.Book.Grid.expensive
#print axioms Rainbow.Book.Grid.expensive
#check Rainbow.Book.Grid.thick_cost
#print axioms Rainbow.Book.Grid.thick_cost

-- GroupCosts.lean
#check Rainbow.Gem.inside_cap
#print axioms Rainbow.Gem.inside_cap
#check Rainbow.Gem.outside_cap
#print axioms Rainbow.Gem.outside_cap
#check Rainbow.Gem.right_sym
#print axioms Rainbow.Gem.right_sym
#check Rainbow.Gem.sum_outside
#print axioms Rainbow.Gem.sum_outside
#check Rainbow.Gem.sum_inside
#print axioms Rainbow.Gem.sum_inside
#check Rainbow.Gem.right_mass
#print axioms Rainbow.Gem.right_mass
#check Rainbow.Gem.group_total
#print axioms Rainbow.Gem.group_total

-- Harmonic.lean
#check Rainbow.harmonic
#print axioms Rainbow.harmonic

-- Hot.lean
#check Rainbow.Gem.seven
#print axioms Rainbow.Gem.seven
#check Rainbow.Gem.fresh
#print axioms Rainbow.Gem.fresh
#check Rainbow.Gem.join_colour
#print axioms Rainbow.Gem.join_colour
#check Rainbow.Gem.compare_spines
#print axioms Rainbow.Gem.compare_spines
#check Rainbow.Gem.relaxed
#print axioms Rainbow.Gem.relaxed

-- Ledger.lean
#check Rainbow.Gem.symmetric
#print axioms Rainbow.Gem.symmetric
#check Rainbow.Gem.mixed_cost
#print axioms Rainbow.Gem.mixed_cost
#check Rainbow.Gem.bill_add
#print axioms Rainbow.Gem.bill_add
#check Rainbow.Gem.split_mass
#print axioms Rainbow.Gem.split_mass
#check Rainbow.Gem.bill_sum
#print axioms Rainbow.Gem.bill_sum
#check Rainbow.Gem.ledger
#print axioms Rainbow.Gem.ledger

-- LinearLower.lean
#check Rainbow.Graph.copy_of_degrees
#print axioms Rainbow.Graph.copy_of_degrees
#check Rainbow.Graph.linear_lower
#print axioms Rainbow.Graph.linear_lower

-- Multiscale.lean
#check Rainbow.Book.layers
#print axioms Rainbow.Book.layers

-- Omissions.lean
#check Rainbow.Gem.short_lists
#print axioms Rainbow.Gem.short_lists
#check Rainbow.Gem.unlisted
#print axioms Rainbow.Gem.unlisted

-- Ordered.lean
#check Rainbow.Graph.OrderedSplit.split
#print axioms Rainbow.Graph.OrderedSplit.split
#check Rainbow.Graph.ordered_of_copy
#print axioms Rainbow.Graph.ordered_of_copy
#check Rainbow.Graph.simultaneous_ordered
#print axioms Rainbow.Graph.simultaneous_ordered
#check Rainbow.Graph.ordered_upper
#print axioms Rainbow.Graph.ordered_upper
#check Rainbow.Graph.ordered_threshold
#print axioms Rainbow.Graph.ordered_threshold

-- Packing.lean
#check Rainbow.Book.extend
#print axioms Rainbow.Book.extend
#check Rainbow.Book.transversal
#print axioms Rainbow.Book.transversal
#check Rainbow.Book.spine_cover
#print axioms Rainbow.Book.spine_cover
#check Rainbow.Book.crossing
#print axioms Rainbow.Book.crossing

-- PaintRows.lean
#check Rainbow.Unequal.construct
#print axioms Rainbow.Unequal.construct
#check Rainbow.Unequal.transport
#print axioms Rainbow.Unequal.transport

-- Paired.lean
#check Rainbow.Book.paint_mass
#print axioms Rainbow.Book.paint_mass
#check Rainbow.Book.paired
#print axioms Rainbow.Book.paired

-- Payments.lean
#check Rainbow.Book.pay
#print axioms Rainbow.Book.pay
#check Rainbow.Book.row_ok
#print axioms Rainbow.Book.row_ok
#check Rainbow.Book.collect
#print axioms Rainbow.Book.collect

-- Peel.lean
#check Rainbow.low
#print axioms Rainbow.low
#check Rainbow.core_loss
#print axioms Rainbow.core_loss
#check Rainbow.peel
#print axioms Rainbow.peel

-- Realize.lean
#check Rainbow.Realization.glue_sym
#print axioms Rainbow.Realization.glue_sym
#check Rainbow.Realization.glue_mass
#print axioms Rainbow.Realization.glue_mass
#check Rainbow.Realization.glue_cycle
#print axioms Rainbow.Realization.glue_cycle
#check Rainbow.Realization.on_set
#print axioms Rainbow.Realization.on_set
#check Rainbow.realize
#print axioms Rainbow.realize

-- Rectangle.lean
#check Rainbow.Rectangle.mem_live
#print axioms Rainbow.Rectangle.mem_live
#check Rainbow.Rectangle.total_live
#print axioms Rainbow.Rectangle.total_live
#check Rainbow.Rectangle.debit
#print axioms Rainbow.Rectangle.debit
#check Rainbow.Rectangle.fill
#print axioms Rainbow.Rectangle.fill

-- Relaxed.lean

-- Reserve.lean
#check Rainbow.Gem.reserve
#print axioms Rainbow.Gem.reserve

-- Results.lean
#check Rainbow.Gem.host_size
#print axioms Rainbow.Gem.host_size
#check Rainbow.Gem.universal_thin
#print axioms Rainbow.Gem.universal_thin
#check Rainbow.Gem.simultaneous
#print axioms Rainbow.Gem.simultaneous
#check Rainbow.Gem.tree_bound
#print axioms Rainbow.Gem.tree_bound
#check Rainbow.Gem.path_bound
#print axioms Rainbow.Gem.path_bound
#check Rainbow.Gem.gem
#print axioms Rainbow.Gem.gem
#check Rainbow.Gem.classification
#print axioms Rainbow.Gem.classification

-- Return.lean
#check Rainbow.deep_sub
#print axioms Rainbow.deep_sub
#check Rainbow.deep_loss
#print axioms Rainbow.deep_loss
#check Rainbow.step_out
#print axioms Rainbow.step_out
#check Rainbow.return_path
#print axioms Rainbow.return_path
#check Rainbow.seed
#print axioms Rainbow.seed
#check Rainbow.return_forced
#print axioms Rainbow.return_forced
#check Rainbow.square_low
#print axioms Rainbow.square_low

-- RowShares.lean
#check Rainbow.Unequal.assign
#print axioms Rainbow.Unequal.assign
#check Rainbow.Unequal.rows
#print axioms Rainbow.Unequal.rows

-- Shield.lean
#check Rainbow.Book.Touch.flip
#print axioms Rainbow.Book.Touch.flip
#check Rainbow.Book.no_three
#print axioms Rainbow.Book.no_three
#check Rainbow.Book.paint_sym
#print axioms Rainbow.Book.paint_sym
#check Rainbow.Book.protected_paint
#print axioms Rainbow.Book.protected_paint

-- Shift.lean
#check Rainbow.Book.shifted_harmonic
#print axioms Rainbow.Book.shifted_harmonic

-- Simultaneous.lean
#check Rainbow.witness
#print axioms Rainbow.witness
#check Rainbow.square_witness
#print axioms Rainbow.square_witness
#check Rainbow.simultaneous
#print axioms Rainbow.simultaneous

-- Slots.lean
#check Rainbow.Gem.v_small
#print axioms Rainbow.Gem.v_small
#check Rainbow.Gem.v_bound
#print axioms Rainbow.Gem.v_bound
#check Rainbow.Gem.slots
#print axioms Rainbow.Gem.slots

-- SmallTrees.lean
#check Rainbow.SmallTrees.small_isos
#print axioms Rainbow.SmallTrees.small_isos
#check Rainbow.SmallTrees.not_iso
#print axioms Rainbow.SmallTrees.not_iso
#check Rainbow.SmallTrees.book_twoTree
#print axioms Rainbow.SmallTrees.book_twoTree
#check Rainbow.SmallTrees.square_twoTree
#print axioms Rainbow.SmallTrees.square_twoTree
#check Rainbow.SmallTrees.iso_threshold
#print axioms Rainbow.SmallTrees.iso_threshold
#check Rainbow.SmallTrees.edge_infinite
#print axioms Rainbow.SmallTrees.edge_infinite
#check Rainbow.SmallTrees.small_threshold
#print axioms Rainbow.SmallTrees.small_threshold
#check Rainbow.SmallTrees.large_copy
#print axioms Rainbow.SmallTrees.large_copy
#check Rainbow.SmallTrees.square_copy
#print axioms Rainbow.SmallTrees.square_copy

-- Sparsity.lean
#check Rainbow.Gem.thin_map
#print axioms Rainbow.Gem.thin_map
#check Rainbow.Gem.thin_grow
#print axioms Rainbow.Gem.thin_grow
#check Rainbow.Gem.thin_paint
#print axioms Rainbow.Gem.thin_paint
#check Rainbow.Gem.edge_bound
#print axioms Rainbow.Gem.edge_bound
#check Rainbow.Gem.no_gem
#print axioms Rainbow.Gem.no_gem
#check Rainbow.Gem.no_book
#print axioms Rainbow.Gem.no_book

-- SpineDegree.lean
#check Rainbow.Book.count_same
#print axioms Rainbow.Book.count_same
#check Rainbow.Book.row_palette
#print axioms Rainbow.Book.row_palette
#check Rainbow.Book.few_light
#print axioms Rainbow.Book.few_light
#check Rainbow.Book.small_row
#print axioms Rainbow.Book.small_row

-- Spines.lean
#check Rainbow.Book.mem_sel
#print axioms Rainbow.Book.mem_sel
#check Rainbow.Book.all_count
#print axioms Rainbow.Book.all_count
#check Rainbow.Book.smaller
#print axioms Rainbow.Book.smaller
#check Rainbow.Book.split_count
#print axioms Rainbow.Book.split_count
#check Rainbow.Book.swap_count
#print axioms Rainbow.Book.swap_count
#check Rainbow.Book.times
#print axioms Rainbow.Book.times
#check Rainbow.Book.below
#print axioms Rainbow.Book.below
#check Rainbow.Book.by_label
#print axioms Rainbow.Book.by_label
#check Rainbow.Book.freq_sum
#print axioms Rainbow.Book.freq_sum
#check Rainbow.Book.mem_pop
#print axioms Rainbow.Book.mem_pop
#check Rainbow.Book.pop_bound
#print axioms Rainbow.Book.pop_bound
#check Rainbow.Book.total_rows
#print axioms Rainbow.Book.total_rows
#check Rainbow.Book.both
#print axioms Rainbow.Book.both

-- Square.lean

-- Star.lean
#check Rainbow.Sparse.used
#print axioms Rainbow.Sparse.used
#check Rainbow.Sparse.room
#print axioms Rainbow.Sparse.room
#check Rainbow.fresh
#print axioms Rainbow.fresh
#check Rainbow.next_trail
#print axioms Rainbow.next_trail
#check Rainbow.Sparse.path
#print axioms Rainbow.Sparse.path
#check Rainbow.collision
#print axioms Rainbow.collision
#check Rainbow.Sparse.cycle
#print axioms Rainbow.Sparse.cycle
#check Rainbow.big_star
#print axioms Rainbow.big_star

-- Threshold.lean
#check Rainbow.RingIn.copy
#print axioms Rainbow.RingIn.copy
#check Rainbow.family_budget
#print axioms Rainbow.family_budget
#check Rainbow.pseudoforest_divisor
#print axioms Rainbow.pseudoforest_divisor
#check Rainbow.pseudoforest_lower
#print axioms Rainbow.pseudoforest_lower
#check Rainbow.square_lower
#print axioms Rainbow.square_lower
#check Rainbow.cyclic_upper
#print axioms Rainbow.cyclic_upper
#check Rainbow.pseudoforest_threshold
#print axioms Rainbow.pseudoforest_threshold
#check Rainbow.cycle_threshold
#print axioms Rainbow.cycle_threshold
#check Rainbow.square_threshold
#print axioms Rainbow.square_threshold

-- Tips.lean
#check Rainbow.Book.bright_size
#print axioms Rainbow.Book.bright_size
#check Rainbow.Book.cap_many
#print axioms Rainbow.Book.cap_many
#check Rainbow.Book.star_fiber
#print axioms Rainbow.Book.star_fiber
#check Rainbow.Book.short_lists
#print axioms Rainbow.Book.short_lists
#check Rainbow.Book.unlisted
#print axioms Rainbow.Book.unlisted

-- Trail.lean
#check Rainbow.mem_vert
#print axioms Rainbow.mem_vert
#check Rainbow.mem_link
#print axioms Rainbow.mem_link
#check Rainbow.verts_le
#print axioms Rainbow.verts_le
#check Rainbow.links_le
#print axioms Rainbow.links_le
#check Rainbow.Trail.start
#print axioms Rainbow.Trail.start
#check Rainbow.snoc_old
#print axioms Rainbow.snoc_old
#check Rainbow.snoc_last
#print axioms Rainbow.snoc_last
#check Rainbow.add_inj
#print axioms Rainbow.add_inj
#check Rainbow.Trail.diff_snoc
#print axioms Rainbow.Trail.diff_snoc
#check Rainbow.Trail.step
#print axioms Rainbow.Trail.step
#check Rainbow.Trail.close
#print axioms Rainbow.Trail.close
#check Rainbow.verts_snoc
#print axioms Rainbow.verts_snoc
#check Rainbow.links_snoc
#print axioms Rainbow.links_snoc
#check Rainbow.Trail.clean
#print axioms Rainbow.Trail.clean
#check Rainbow.RingIn.mono
#print axioms Rainbow.RingIn.mono

-- Transfer.lean
#check Rainbow.Book.not_small
#print axioms Rainbow.Book.not_small
#check Rainbow.Book.three_choices
#print axioms Rainbow.Book.three_choices
#check Rainbow.Book.transfer
#print axioms Rainbow.Book.transfer

-- Transition.lean
#check Rainbow.Book.one_page
#print axioms Rainbow.Book.one_page
#check Rainbow.Book.separation
#print axioms Rainbow.Book.separation

-- Unequal.lean
#check Rainbow.Unequal.debit
#print axioms Rainbow.Unequal.debit

-- Upper.lean
#check Rainbow.Cuts.parameters
#print axioms Rainbow.Cuts.parameters
#check Rainbow.upper
#print axioms Rainbow.upper

-- UpperCuts.lean
#check Rainbow.Cuts.refund
#print axioms Rainbow.Cuts.refund
#check Rainbow.Cuts.spent
#print axioms Rainbow.Cuts.spent
#check Rainbow.Cuts.afford
#print axioms Rainbow.Cuts.afford
#check Rainbow.Cuts.splitCut
#print axioms Rainbow.Cuts.splitCut
#check Rainbow.Cuts.star
#print axioms Rainbow.Cuts.star
#check Rainbow.Cuts.pull
#print axioms Rainbow.Cuts.pull
#check Rainbow.Cuts.pullMany
#print axioms Rainbow.Cuts.pullMany
#check Rainbow.Cuts.base
#print axioms Rainbow.Cuts.base
#check Rainbow.Cuts.emptyReady
#print axioms Rainbow.Cuts.emptyReady
#check Rainbow.Cuts.manyZero
#print axioms Rainbow.Cuts.manyZero
#check Rainbow.Cuts.manyOne
#print axioms Rainbow.Cuts.manyOne
#check Rainbow.Cuts.stepEdges
#print axioms Rainbow.Cuts.stepEdges
#check Rainbow.Cuts.twice
#print axioms Rainbow.Cuts.twice
#check Rainbow.Cuts.cross
#print axioms Rainbow.Cuts.cross
#check Rainbow.Cuts.least
#print axioms Rainbow.Cuts.least
#check Rainbow.Cuts.clusters
#print axioms Rainbow.Cuts.clusters
#check Rainbow.Cuts.stars
#print axioms Rainbow.Cuts.stars

-- UpperGrowth.lean
#check Rainbow.Cuts.grow
#print axioms Rainbow.Cuts.grow
#check Rainbow.Cuts.mass_le
#print axioms Rainbow.Cuts.mass_le
#check Rainbow.Cuts.total_le
#print axioms Rainbow.Cuts.total_le
#check Rainbow.Cuts.mass_spend
#print axioms Rainbow.Cuts.mass_spend
#check Rainbow.Cuts.stillLarge
#print axioms Rainbow.Cuts.stillLarge
#check Rainbow.Cuts.trim
#print axioms Rainbow.Cuts.trim
#check Rainbow.Cuts.reserve
#print axioms Rainbow.Cuts.reserve
#check Rainbow.Cuts.exactOrder
#print axioms Rainbow.Cuts.exactOrder
#check Rainbow.Cuts.extend
#print axioms Rainbow.Cuts.extend

-- UpperPlan.lean

-- UpperPotential.lean
#check Rainbow.Cuts.save
#print axioms Rainbow.Cuts.save
#check Rainbow.Cuts.progress
#print axioms Rainbow.Cuts.progress

-- UpperSplit.lean
#check Rainbow.Cuts.splitSize
#print axioms Rainbow.Cuts.splitSize

run_cmd do
  let env ← getEnv
  let mut decls : Std.HashSet Name := {}
  for moduleName in env.header.moduleNames, info in env.header.moduleData do
    if (`Rainbow).isPrefixOf moduleName then
      for id in info.constNames do decls := decls.insert id
  if decls.isEmpty then throwError "Empty library"
  let action : CollectAxioms.M Unit := decls.toArray.forM CollectAxioms.collect
  let (_, state) := (action.run env).run {}
  for ax in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError "Unapproved axiom {ax}"
  logInfo m!"PASS transitive axiom audit for {decls.size} declarations, union {state.axioms}"
