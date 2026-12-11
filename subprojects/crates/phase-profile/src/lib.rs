//! Compact, ordered workload profiles for scheduling advice.
//!
//! The adjacent-pair folding algorithm comes from the MIT-licensed Tribuchet worker
//! ([source](https://github.com/connorbaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/crates/tribuchet/src/worker/arbiter/profile.rs)).
//! Inputs are adjacent intervals from one workload and meter epoch. The caller
//! supplies deltas from the correct baseline and handles rebinding or meter resets.
//! The profile preserves counter sums and the maximum sampled memory. It gives
//! neither a continuous resource bound nor a guarantee about the next execution.

pub const MAX_POINTS: usize = 64;

/// One sampled interval, with optional instantaneous observations at its end.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Sample {
    /// Elapsed time excluding time spent frozen.
    pub running_usec: u64,
    /// Summed CPU time charged by the meter across cores.
    pub cpu_usec: u64,
    pub runnable_threads: Option<u32>,
    pub memory_bytes: Option<u64>,
}

/// Exact inputs to a mean over observed runnable counts.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct RunnableObservations {
    pub total_threads: u128,
    /// Zero means unavailable. Each observed count has equal weight.
    pub count: u64,
}

/// Summary of a nonempty contiguous sequence of samples.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Point {
    pub samples: u64,
    pub running_usec: u128,
    pub cpu_usec: u128,
    pub runnable: RunnableObservations,
    pub max_sampled_memory_bytes: Option<u64>,
}

impl From<Sample> for Point {
    fn from(sample: Sample) -> Self {
        Self {
            samples: 1,
            running_usec: u128::from(sample.running_usec),
            cpu_usec: u128::from(sample.cpu_usec),
            runnable: RunnableObservations {
                total_threads: u128::from(sample.runnable_threads.unwrap_or(0)),
                count: u64::from(sample.runnable_threads.is_some()),
            },
            max_sampled_memory_bytes: sample.memory_bytes,
        }
    }
}

impl Point {
    fn combine(self, next: Self) -> Self {
        Self {
            samples: self.samples + next.samples,
            running_usec: self.running_usec + next.running_usec,
            cpu_usec: self.cpu_usec + next.cpu_usec,
            runnable: RunnableObservations {
                total_threads: self.runnable.total_threads + next.runnable.total_threads,
                count: self.runnable.count + next.runnable.count,
            },
            max_sampled_memory_bytes: self
                .max_sampled_memory_bytes
                .max(next.max_sampled_memory_bytes),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PushError {
    OutOfOrder { expected: u64, received: u64 },
    SampleCountOverflow,
}

/// A bounded profile. Full points cover the same number of samples. The last
/// point may be short. The point limit is independent of run length.
#[derive(Clone, Debug)]
pub struct Profile {
    points: Vec<Point>,
    samples_per_point: u64,
    sample_count: u64,
}

impl Default for Profile {
    fn default() -> Self {
        Self {
            points: Vec::new(),
            samples_per_point: 1,
            sample_count: 0,
        }
    }
}

impl Profile {
    #[must_use]
    pub fn points(&self) -> &[Point] {
        &self.points
    }

    #[must_use]
    pub const fn sample_count(&self) -> u64 {
        self.sample_count
    }

    /// Append the next sample, starting with ordinal zero. Duplicate and
    /// skipped ordinals leave the profile unchanged. A caller that wants
    /// successful replay needs a separate receipt for the original sample.
    pub fn push(&mut self, ordinal: u64, sample: Sample) -> Result<(), PushError> {
        if ordinal != self.sample_count {
            return Err(PushError::OutOfOrder {
                expected: self.sample_count,
                received: ordinal,
            });
        }

        // Combine only disjoint points from this stream. The accepted count
        // bounds even the sum of u64::MAX at every sample in a u128.
        self.sample_count = self
            .sample_count
            .checked_add(1)
            .ok_or(PushError::SampleCountOverflow)?;

        let point = sample.into();
        if let Some(last) = self.points.last_mut()
            && last.samples < self.samples_per_point
        {
            *last = last.combine(point);
        } else {
            if self.points.len() == MAX_POINTS {
                self.merge_adjacent_pairs();
            }
            self.points.push(point);
        }
        Ok(())
    }

    fn merge_adjacent_pairs(&mut self) {
        // All 64 points are full here, so twice their width fits in the
        // accepted count. Write each pair's summary before reading later pairs.
        for output in 0..(MAX_POINTS / 2) {
            self.points[output] = self.points[output * 2].combine(self.points[output * 2 + 1]);
        }
        self.points.truncate(MAX_POINTS / 2);
        self.samples_per_point *= 2;
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sample(running_usec: u64, runnable_threads: u32, memory_bytes: u64) -> Sample {
        Sample {
            running_usec,
            cpu_usec: running_usec * u64::from(runnable_threads),
            runnable_threads: Some(runnable_threads),
            memory_bytes: Some(memory_bytes),
        }
    }

    #[test]
    fn adjacent_pairs_keep_sums_runnable_counts_and_sampled_peaks() -> Result<(), PushError> {
        let mut profile = Profile::default();
        for runnable_threads in 0..64u32 {
            let ordinal = u64::from(runnable_threads);
            profile.push(
                ordinal,
                sample(200_000 + ordinal, runnable_threads, 100 - ordinal),
            )?;
        }
        assert_eq!(profile.points().len(), MAX_POINTS);

        profile.push(64, sample(1, 64, 1))?;
        assert_eq!(profile.points().len(), 33);
        assert_eq!(
            profile.points()[0],
            Point {
                samples: 2,
                running_usec: 400_001,
                cpu_usec: 200_001,
                runnable: RunnableObservations {
                    total_threads: 1,
                    count: 2,
                },
                max_sampled_memory_bytes: Some(100),
            },
        );
        assert_eq!(profile.points()[1].cpu_usec, 200_002 * 2 + 200_003 * 3);
        assert_eq!(profile.points()[32], Point::from(sample(1, 64, 1)));
        Ok(())
    }

    #[test]
    fn late_burst_survives_compaction_for_the_traced_workload() -> Result<(), PushError> {
        let mut profile = Profile::default();
        let serial_ticks = 40 * 300;
        let burst_ticks = 5 * 300;
        for ordinal in 0..serial_ticks {
            profile.push(ordinal, sample(200_000, 1, 1 << 30))?;
        }
        for ordinal in serial_ticks..(serial_ticks + burst_ticks) {
            profile.push(ordinal, sample(200_000, 64, 8 << 30))?;
        }
        profile.push(
            serial_ticks + burst_ticks,
            Sample {
                running_usec: 7,
                cpu_usec: 3,
                runnable_threads: None,
                memory_bytes: None,
            },
        )?;

        let points = profile.points();
        assert!((32..=MAX_POINTS).contains(&points.len()));
        let first = points[0].runnable;
        assert_ne!(first.count, 0);
        assert_eq!(first.total_threads, u128::from(first.count));
        let last = points[points.len() - 1];
        assert_eq!(last.runnable.count + 1, last.samples);
        assert_eq!(
            last.runnable.total_threads,
            64 * u128::from(last.runnable.count)
        );
        assert_eq!(last.max_sampled_memory_bytes, Some(8 << 30));
        assert_eq!(
            points.iter().map(|point| point.running_usec).sum::<u128>(),
            45 * 60 * 1_000_000 + 7
        );
        assert_eq!(
            points.iter().map(|point| point.cpu_usec).sum::<u128>(),
            (40 * 300 + 5 * 300 * 64) * 200_000 + 3
        );
        Ok(())
    }

    #[test]
    fn retries_and_gaps_do_not_double_charge_or_erase_missing_observations() -> Result<(), PushError>
    {
        let mut profile = Profile::default();
        let unknown = Sample {
            running_usec: u64::MAX,
            cpu_usec: u64::MAX,
            runnable_threads: None,
            memory_bytes: None,
        };
        let zero = Sample {
            runnable_threads: Some(0),
            memory_bytes: Some(0),
            ..unknown
        };
        assert_eq!(profile.points(), []);
        profile.push(0, unknown)?;
        for ordinal in [0, 2] {
            assert_eq!(
                profile.push(ordinal, zero),
                Err(PushError::OutOfOrder {
                    expected: 1,
                    received: ordinal
                })
            );
        }
        assert_eq!(profile.points(), &[Point::from(unknown)]);
        profile.push(1, zero)?;
        assert_eq!(profile.sample_count(), 2);
        assert_eq!(profile.points(), &[Point::from(unknown), Point::from(zero)]);
        assert_eq!(
            profile
                .points()
                .iter()
                .map(|point| point.cpu_usec)
                .sum::<u128>(),
            2 * u128::from(u64::MAX)
        );
        Ok(())
    }
}
