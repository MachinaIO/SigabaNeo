//! Ownership-preserving tile schedules shared by runtime and measurement.
//!
//! Stored intervals are independent of compute widths. Jobs are generated lazily
//! so a schedule does not allocate one host descriptor for every future wave.

use serde::Serialize;

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize)]
pub struct TileInterval {
    pub device: usize,
    pub start: usize,
    pub end: usize,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize)]
pub struct TileJob {
    pub device: usize,
    pub source_interval: usize,
    pub start: usize,
    pub end: usize,
}

/// A repeated affine run of equal-width jobs in one owner interval.
/// Its size is independent of the number of jobs; at most a full run and
/// one tail are needed per interval.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize)]
pub struct TileRun {
    pub device: usize,
    pub source_interval: usize,
    pub start: usize,
    pub width: usize,
    pub count: usize,
}

impl TileRun {
    pub fn job(&self, index: usize) -> Option<TileJob> {
        if index >= self.count {
            return None;
        }
        let start = self.start.checked_add(index.checked_mul(self.width)?)?;
        Some(TileJob {
            device: self.device,
            source_interval: self.source_interval,
            start,
            end: start.checked_add(self.width)?,
        })
    }
}

/// One distinct fleet wave shape of an actual schedule: the active devices with
/// their local job widths, how many waves have exactly that shape, and the
/// representative jobs of the first such wave with their global tile ranges.
/// `sum(multiplicity)` over all classes equals `wave_count`.
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct TileWaveClass {
    pub jobs: Vec<TileJob>,
    pub multiplicity: usize,
    pub first_wave: usize,
}

/// A contiguous run of resource-equivalent waves of a bounded sibling batch.
/// Job indices refer to the original sibling and its local source interval,
/// just as execution does. Position-sensitive work must use the original
/// schedules to expand `first_wave..first_wave + multiplicity`.
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct TileBatchWaveClass {
    pub jobs: Vec<(usize, TileJob)>,
    pub multiplicity: usize,
    pub first_wave: usize,
}

/// A run of consecutive waves on one device with one local job width.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct DeviceWaveSegment {
    wave_start: usize,
    wave_end: usize,
    source_interval: usize,
    tile_start: usize,
    width: usize,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct TileSchedule {
    intervals: Vec<TileInterval>,
    widths: Vec<usize>,
    owners: Vec<Vec<usize>>,
    local_job_counts: Vec<usize>,
    wave_count: usize,
    /// The fixed executor's global sibling slot which produced this schedule.
    /// Keeping the slot/rotation on the schedule prevents compressed wave
    /// consumers from accidentally reusing instance zero's owner class.
    instance_slot: usize,
    rotation_class: usize,
}

#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum GpuScheduleError {
    #[error("GPU tile schedule requires at least one configured device")]
    EmptyFleet,
    #[error("GPU tile intervals must cover every tile exactly once in global order")]
    InvalidCoverage,
    #[error("GPU tile owner {0} is outside the configured fleet")]
    InvalidOwner(usize),
    #[error("active GPU tile owner {0} has zero capacity")]
    ZeroCapacity(usize),
    #[error("GPU tile job count overflow")]
    Overflow,
}

impl TileSchedule {
    /// Inputs already include the primitive's source/range boundaries. Idle
    /// devices may have zero capacity; each nonempty interval must have an owner.
    pub fn new(
        tiles: usize,
        widths: Vec<usize>,
        intervals: Vec<TileInterval>,
    ) -> Result<Self, GpuScheduleError> {
        Self::new_for_instance(tiles, widths, intervals, 0, 0)
    }

    pub fn new_for_instance(
        tiles: usize,
        widths: Vec<usize>,
        intervals: Vec<TileInterval>,
        instance_slot: usize,
        rotation_class: usize,
    ) -> Result<Self, GpuScheduleError> {
        if widths.is_empty() {
            return Err(GpuScheduleError::EmptyFleet);
        }
        let mut owners = vec![Vec::new(); widths.len()];
        let mut local_job_counts = vec![0usize; widths.len()];
        let mut next = 0;
        for (index, interval) in intervals.iter().enumerate() {
            let width = *widths
                .get(interval.device)
                .ok_or(GpuScheduleError::InvalidOwner(interval.device))?;
            if interval.start != next || interval.start >= interval.end || interval.end > tiles {
                return Err(GpuScheduleError::InvalidCoverage);
            }
            if width == 0 {
                return Err(GpuScheduleError::ZeroCapacity(interval.device));
            }
            let jobs = (interval.end - interval.start).div_ceil(width);
            local_job_counts[interval.device] = local_job_counts[interval.device]
                .checked_add(jobs)
                .ok_or(GpuScheduleError::Overflow)?;
            owners[interval.device].push(index);
            next = interval.end;
        }
        if next != tiles {
            return Err(GpuScheduleError::InvalidCoverage);
        }
        let wave_count = local_job_counts.iter().copied().max().unwrap_or(0);
        Ok(Self {
            intervals,
            widths,
            owners,
            local_job_counts,
            wave_count,
            instance_slot,
            rotation_class,
        })
    }

    pub fn instance_slot(&self) -> usize {
        self.instance_slot
    }

    pub fn rotation_class(&self) -> usize {
        self.rotation_class
    }

    /// Replace the accounting rotation class while retaining the exact
    /// schedule geometry.  Warmup uses one combined class for all layouts
    /// participating in a primitive (output, inputs, and retained owners),
    /// whereas this schedule was initially constructed from one layout.
    pub fn with_rotation_class(mut self, rotation_class: usize) -> Self {
        self.rotation_class = rotation_class;
        self
    }

    /// Array relations for every repeated tile job, without enumerating
    /// waves or allocating descriptors proportional to tiles / width.
    pub fn runs(&self) -> impl Iterator<Item = TileRun> + '_ {
        self.intervals
            .iter()
            .enumerate()
            .flat_map(|(source_interval, interval)| {
                let width = self.widths[interval.device];
                let tiles = interval.end - interval.start;
                let count = tiles / width;
                let tail = tiles % width;
                [
                    (count > 0).then_some(TileRun {
                        device: interval.device,
                        source_interval,
                        start: interval.start,
                        width,
                        count,
                    }),
                    (tail > 0).then_some(TileRun {
                        device: interval.device,
                        source_interval,
                        start: interval.start + count * width,
                        width: tail,
                        count: 1,
                    }),
                ]
                .into_iter()
                .flatten()
            })
    }

    pub fn local_job_counts(&self) -> &[usize] {
        &self.local_job_counts
    }

    /// Admitted local job width per device; idle devices may report zero.
    pub fn widths(&self) -> &[usize] {
        &self.widths
    }

    fn device_segments(&self, device: usize) -> Vec<DeviceWaveSegment> {
        let width = self.widths[device];
        let mut segments = Vec::new();
        let mut wave = 0usize;
        for &index in &self.owners[device] {
            let interval = self.intervals[index];
            let tiles = interval.end - interval.start;
            let full = tiles / width;
            if full > 0 {
                segments.push(DeviceWaveSegment {
                    wave_start: wave,
                    wave_end: wave + full,
                    source_interval: index,
                    tile_start: interval.start,
                    width,
                });
                wave += full;
            }
            let tail = tiles % width;
            if tail > 0 {
                segments.push(DeviceWaveSegment {
                    wave_start: wave,
                    wave_end: wave + 1,
                    source_interval: index,
                    tile_start: interval.start + full * width,
                    width: tail,
                });
                wave += 1;
            }
        }
        segments
    }

    fn segment_job(device: usize, segment: &DeviceWaveSegment, wave: usize) -> TileJob {
        let start = segment.tile_start + (wave - segment.wave_start) * segment.width;
        TileJob {
            device,
            source_interval: segment.source_interval,
            start,
            end: start + segment.width,
        }
    }

    /// The jobs of one wave without generating the preceding waves. Equal to
    /// `waves().nth(wave)`; empty when `wave >= wave_count()`.
    pub fn wave_jobs(&self, wave: usize) -> Vec<TileJob> {
        (0..self.widths.len())
            .filter_map(|device| {
                self.device_segments(device)
                    .iter()
                    .find(|segment| segment.wave_start <= wave && wave < segment.wave_end)
                    .map(|segment| Self::segment_job(device, segment, wave))
            })
            .collect()
    }

    /// Distinct owner/width classes without enumerating every future wave.
    pub fn wave_classes(&self) -> Vec<TileWaveClass> {
        Self::batch_wave_classes(&[self])
            .into_iter()
            .map(|class| TileWaveClass {
                jobs: class.jobs.into_iter().map(|(_, job)| job).collect(),
                multiplicity: class.multiplicity,
                first_wave: class.first_wave,
            })
            .collect()
    }

    /// The same bounded sibling grouping used by native batch submission.
    /// Iteration retains only the per-owner cursors and the current wave.
    pub fn batch_waves<'a>(
        schedules: &[&'a Self],
    ) -> impl Iterator<Item = Vec<(usize, TileJob)>> + 'a {
        let mut waves = schedules
            .iter()
            .map(|schedule| schedule.waves())
            .collect::<Vec<_>>();
        std::iter::from_fn(move || {
            let jobs = waves
                .iter_mut()
                .enumerate()
                .flat_map(|(instance, waves)| {
                    waves
                        .next()
                        .into_iter()
                        .flatten()
                        .map(move |job| (instance, job))
                })
                .collect::<Vec<_>>();
            (!jobs.is_empty()).then_some(jobs)
        })
    }

    /// Compress the actual sibling schedules by source owner and local width.
    /// Complexity depends on stored intervals, not the number of tile waves.
    /// Different siblings/owners never collapse merely because widths match.
    pub fn batch_wave_classes(schedules: &[&Self]) -> Vec<TileBatchWaveClass> {
        let segments = schedules
            .iter()
            .enumerate()
            .flat_map(|(instance, schedule)| {
                (0..schedule.widths.len())
                    .map(move |device| (instance, device, schedule.device_segments(device)))
            })
            .collect::<Vec<_>>();
        let mut boundaries = segments
            .iter()
            .flat_map(|(_, _, segments)| segments)
            .flat_map(|segment| [segment.wave_start, segment.wave_end])
            .collect::<Vec<_>>();
        boundaries.sort_unstable();
        boundaries.dedup();
        let mut classes: Vec<TileBatchWaveClass> = Vec::new();
        for range in boundaries.windows(2) {
            let (start, end) = (range[0], range[1]);
            let jobs = segments
                .iter()
                .filter_map(|(instance, device, segments)| {
                    segments
                        .iter()
                        .find(|segment| segment.wave_start <= start && start < segment.wave_end)
                        .map(|segment| (*instance, Self::segment_job(*device, segment, start)))
                })
                .collect::<Vec<_>>();
            if jobs.is_empty() {
                continue;
            }
            // Source indices advance monotonically and finished siblings never
            // return. Merge adjacent runs only: this preserves a contiguous
            // wave range for consumers that need the exact tile offsets.
            if let Some(existing) = classes.last_mut().filter(|class| {
                class.first_wave + class.multiplicity == start
                    && class.jobs.len() == jobs.len()
                    && class.jobs.iter().zip(&jobs).all(|((a, left), (b, right))| {
                        a == b
                            && left.device == right.device
                            && left.source_interval == right.source_interval
                            && left.end - left.start == right.end - right.start
                    })
            }) {
                existing.multiplicity += end - start;
            } else {
                classes.push(TileBatchWaveClass {
                    jobs,
                    multiplicity: end - start,
                    first_wave: start,
                });
            }
        }
        classes
    }

    pub fn intervals(&self) -> &[TileInterval] {
        &self.intervals
    }

    /// Actual logical groups, not ceil(tiles / sum(role capacities)).
    pub fn wave_count(&self) -> usize {
        self.wave_count
    }

    /// One job from each owner that still has work. The groups are accounting
    /// descriptors, not a requirement for a device-completion barrier.
    pub fn waves(&self) -> impl Iterator<Item = Vec<TileJob>> + '_ {
        let mut jobs = self
            .owners
            .iter()
            .enumerate()
            .map(|(device, owned)| {
                let width = self.widths[device];
                owned.iter().flat_map(move |index| {
                    let interval = self.intervals[*index];
                    (interval.start..interval.end)
                        .step_by(width)
                        .map(move |start| TileJob {
                            device,
                            source_interval: *index,
                            start,
                            end: start + width.min(interval.end - start),
                        })
                })
            })
            .collect::<Vec<_>>();
        std::iter::from_fn(move || {
            let wave = jobs
                .iter_mut()
                .filter_map(Iterator::next)
                .collect::<Vec<_>>();
            (!wave.is_empty()).then_some(wave)
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn affine_runs_match_existing_jobs_without_expanding_large_counts() {
        for tiles in [1, 7, 270, 544] {
            for width in [1, 3, 17, 1080] {
                let schedule = TileSchedule::new(
                    tiles,
                    vec![width],
                    vec![TileInterval {
                        device: 0,
                        start: 0,
                        end: tiles,
                    }],
                )
                .unwrap();
                let expected = schedule.waves().flatten().collect::<Vec<_>>();
                let runs = schedule.runs().collect::<Vec<_>>();
                assert!(runs.len() <= 2);
                let actual = runs
                    .iter()
                    .flat_map(|run| (0..run.count).map(|i| run.job(i).unwrap()))
                    .collect::<Vec<_>>();
                assert_eq!(actual, expected);
                for run in runs {
                    assert!(run.job(run.count).is_none());
                }
            }
        }
        let huge = TileSchedule::new(
            usize::MAX,
            vec![1],
            vec![TileInterval {
                device: 0,
                start: 0,
                end: usize::MAX,
            }],
        )
        .unwrap();
        let runs = huge.runs().collect::<Vec<_>>();
        assert_eq!(runs.len(), 1);
        assert_eq!(runs[0].count, usize::MAX);
        assert_eq!(runs[0].job(usize::MAX - 1).unwrap().end, usize::MAX);
    }

    #[test]
    fn test_batch_classes_match_native_wave_grouping_and_keep_owner_identity() {
        for tiles in 1..=12 {
            for width in 1..=4 {
                let first = TileSchedule::new(
                    tiles,
                    vec![width],
                    vec![TileInterval {
                        device: 0,
                        start: 0,
                        end: tiles,
                    }],
                )
                .unwrap();
                let second = TileSchedule::new(
                    8,
                    vec![3],
                    vec![
                        TileInterval {
                            device: 0,
                            start: 0,
                            end: 4,
                        },
                        TileInterval {
                            device: 0,
                            start: 4,
                            end: 8,
                        },
                    ],
                )
                .unwrap();
                let schedules = [&first, &second];
                let shape = |jobs: &[(usize, TileJob)]| {
                    jobs.iter()
                        .map(|(instance, job)| {
                            (
                                *instance,
                                job.device,
                                job.source_interval,
                                job.end - job.start,
                            )
                        })
                        .collect::<Vec<_>>()
                };
                let mut expected = std::collections::BTreeMap::new();
                for (wave, jobs) in TileSchedule::batch_waves(&schedules).enumerate() {
                    let entry = expected.entry(shape(&jobs)).or_insert((0, wave, jobs));
                    entry.0 += 1;
                }
                let actual = TileSchedule::batch_wave_classes(&schedules)
                    .into_iter()
                    .map(|class| {
                        (
                            shape(&class.jobs),
                            (class.multiplicity, class.first_wave, class.jobs),
                        )
                    })
                    .collect::<std::collections::BTreeMap<_, _>>();
                assert_eq!(actual, expected);
            }
        }
        let huge = TileSchedule::new(
            usize::MAX,
            vec![1],
            vec![TileInterval {
                device: 0,
                start: 0,
                end: usize::MAX,
            }],
        )
        .unwrap();
        let classes = TileSchedule::batch_wave_classes(&[&huge, &huge]);
        assert_eq!(classes.len(), 1);
        assert_eq!(classes[0].multiplicity, usize::MAX);
        assert_eq!(classes[0].jobs.len(), 2);
    }

    #[test]
    fn test_preserved_ownership_determines_actual_waves() {
        let schedule = TileSchedule::new(
            100,
            vec![10, 90],
            vec![
                TileInterval {
                    device: 0,
                    start: 0,
                    end: 90,
                },
                TileInterval {
                    device: 1,
                    start: 90,
                    end: 100,
                },
            ],
        )
        .unwrap();
        assert_eq!(schedule.local_job_counts(), &[9, 1]);
        assert_eq!(schedule.wave_count(), 9);
        assert_eq!(schedule.waves().count(), 9);
        assert_eq!(
            schedule.waves().next().unwrap(),
            vec![
                TileJob {
                    device: 0,
                    source_interval: 0,
                    start: 0,
                    end: 10
                },
                TileJob {
                    device: 1,
                    source_interval: 1,
                    start: 90,
                    end: 100
                },
            ]
        );
    }

    #[test]
    fn test_wave_classes_and_wave_jobs_match_enumerated_waves() {
        let schedule = TileSchedule::new(
            100,
            vec![10, 90],
            vec![
                TileInterval {
                    device: 0,
                    start: 0,
                    end: 90,
                },
                TileInterval {
                    device: 1,
                    start: 90,
                    end: 100,
                },
            ],
        )
        .unwrap();
        let classes = schedule.wave_classes();
        assert_eq!(
            classes
                .iter()
                .map(|class| class.multiplicity)
                .sum::<usize>(),
            9
        );
        assert_eq!(
            classes
                .iter()
                .map(|class| {
                    (
                        class.multiplicity,
                        class.first_wave,
                        class
                            .jobs
                            .iter()
                            .map(|job| (job.device, job.start, job.end))
                            .collect::<Vec<_>>(),
                    )
                })
                .collect::<Vec<_>>(),
            vec![
                (1, 0, vec![(0, 0, 10), (1, 90, 100)]),
                (8, 1, vec![(0, 10, 20)])
            ]
        );
        for (index, wave) in schedule.waves().enumerate() {
            assert_eq!(schedule.wave_jobs(index), wave);
        }
        assert!(schedule.wave_jobs(9).is_empty());

        let uneven = TileSchedule::new(
            9,
            vec![4, 4, 0],
            vec![
                TileInterval {
                    device: 0,
                    start: 0,
                    end: 2,
                },
                TileInterval {
                    device: 0,
                    start: 2,
                    end: 5,
                },
                TileInterval {
                    device: 1,
                    start: 5,
                    end: 7,
                },
                TileInterval {
                    device: 0,
                    start: 7,
                    end: 9,
                },
            ],
        )
        .unwrap();
        let classes = uneven.wave_classes();
        assert_eq!(
            classes
                .iter()
                .map(|class| class.multiplicity)
                .sum::<usize>(),
            3
        );
        // Wave 0: device 0 width 2, device 1 width 2; waves 1 and 2: device 0 only,
        // widths 3 and 2 respectively, so they are distinct classes.
        assert_eq!(classes.len(), 3);
        for (index, wave) in uneven.waves().enumerate() {
            assert_eq!(uneven.wave_jobs(index), wave);
        }
        let large = TileSchedule::new(
            usize::MAX,
            vec![1],
            vec![TileInterval {
                device: 0,
                start: 0,
                end: usize::MAX,
            }],
        )
        .unwrap();
        let classes = large.wave_classes();
        assert_eq!(classes.len(), 1);
        assert_eq!(classes[0].multiplicity, usize::MAX);
        assert_eq!(large.wave_jobs(usize::MAX - 1)[0].start, usize::MAX - 1);
    }

    #[test]
    fn test_multiple_stored_intervals_on_one_owner_are_never_skipped() {
        let schedule = TileSchedule::new(
            9,
            vec![4, 4, 0],
            vec![
                TileInterval {
                    device: 0,
                    start: 0,
                    end: 2,
                },
                TileInterval {
                    device: 0,
                    start: 2,
                    end: 5,
                },
                TileInterval {
                    device: 1,
                    start: 5,
                    end: 7,
                },
                TileInterval {
                    device: 0,
                    start: 7,
                    end: 9,
                },
            ],
        )
        .unwrap();
        assert_eq!(schedule.local_job_counts(), &[3, 1, 0]);
        let mut jobs = schedule.waves().flatten().collect::<Vec<_>>();
        jobs.sort_by_key(|job| job.start);
        assert_eq!(
            jobs.iter()
                .map(|job| job.source_interval)
                .collect::<Vec<_>>(),
            vec![0, 1, 2, 3]
        );
        assert_eq!(
            jobs.iter()
                .flat_map(|job| job.start..job.end)
                .collect::<Vec<_>>(),
            (0..9).collect::<Vec<_>>()
        );
    }

    #[test]
    fn test_schedule_rejects_gaps_overlaps_and_invalid_owners() {
        for intervals in [
            vec![],
            vec![TileInterval {
                device: 0,
                start: 1,
                end: 3,
            }],
            vec![
                TileInterval {
                    device: 0,
                    start: 0,
                    end: 2,
                },
                TileInterval {
                    device: 0,
                    start: 1,
                    end: 3,
                },
            ],
            vec![TileInterval {
                device: 0,
                start: 0,
                end: 4,
            }],
        ] {
            assert_eq!(
                TileSchedule::new(3, vec![1], intervals),
                Err(GpuScheduleError::InvalidCoverage)
            );
        }
        assert_eq!(
            TileSchedule::new(
                1,
                vec![1],
                vec![TileInterval {
                    device: 1,
                    start: 0,
                    end: 1
                }]
            ),
            Err(GpuScheduleError::InvalidOwner(1))
        );
        assert_eq!(
            TileSchedule::new(
                1,
                vec![0],
                vec![TileInterval {
                    device: 0,
                    start: 0,
                    end: 1
                }]
            ),
            Err(GpuScheduleError::ZeroCapacity(0))
        );
        let empty = TileSchedule::new(0, vec![0, 0], vec![]).unwrap();
        assert_eq!(empty.wave_count(), 0);
        assert_eq!(empty.waves().next(), None);
    }

    #[test]
    fn test_large_schedules_generate_only_requested_jobs() {
        let schedule = TileSchedule::new(
            usize::MAX,
            vec![1],
            vec![TileInterval {
                device: 0,
                start: 0,
                end: usize::MAX,
            }],
        )
        .unwrap();
        assert_eq!(schedule.wave_count(), usize::MAX);
        assert_eq!(
            schedule
                .waves()
                .take(2)
                .map(|wave| wave[0].start)
                .collect::<Vec<_>>(),
            vec![0, 1]
        );
        let wide = TileSchedule::new(
            usize::MAX,
            vec![usize::MAX],
            vec![TileInterval {
                device: 0,
                start: 0,
                end: usize::MAX,
            }],
        )
        .unwrap();
        assert_eq!(wide.wave_count(), 1);
        assert_eq!(wide.waves().next().unwrap()[0].end, usize::MAX);
    }
}
